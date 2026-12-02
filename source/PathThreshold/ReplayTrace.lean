import Lean
import PathThreshold.Rules

/-! Untrusted proof-term reconstruction. Every emitted object is a theorem,
    submitted to Lean's declaration checker. Traces never introduce axioms. -/
namespace PathThreshold.Trace
open Lean Elab Command

private def numbers (s : String) : Array String :=
  ((s.trim.splitOn " ").filter (· != "")).toArray

private def nat (s : String) : CoreM Nat :=
  match s.toNat? with
  | some x => pure x
  | none => throwError "Invalid unsigned integer {s}"

private def integer (s : String) : CoreM Int :=
  match s.toInt? with
  | some x => pure x
  | none => throwError "Invalid signed integer {s}"

private def atomNames : List (String × Name) :=
  [("c",``Atom.col),("g",``Atom.reaches),("s",``Atom.prefixCount)]
private def ruleNames : List (String × Name) :=
  [("row",``Rule.row),("diff",``Rule.diff),("pack",``Rule.pack),("edge",``Rule.edge),
   ("link",``Rule.link),("enough",``Rule.enough),("short",``Rule.short),
   ("stepG",``Rule.stepG),("stepS",``Rule.stepS)]

private def ctor (names : List (String × Name)) (fields : Array String) : CoreM Expr := do
  let some (_,name) := names.find? (fun p => p.1 == fields[0]!) | throwError "Unknown trace constructor"
  return mkAppN (mkConst name) (← (fields.extract 1 fields.size).mapM (fun s => return mkNatLit (← nat s)))

private structure Context where
  pars : Array Expr
  atoms : Array Expr

private def Context.prop (c : Context) (lit : Int) (depth : Nat) : Expr :=
  mkApp2 (mkAppN (mkConst ``Atom.eval) c.pars) (.bvar depth) c.atoms[lit.natAbs]!

private def Context.complement (c : Context) (lit : Int) (depth : Nat) : Expr :=
  let p := c.prop lit depth
  if lit>0 then mkNot p else p

private def close (c : Context) (clause : Array Int) (body : Expr) (isType : Bool) : Expr := Id.run do
  let mut result := body
  for i in (List.range clause.size).reverse do
    let t := c.complement clause[i]! i
    result := if isType then mkForall `h .default t result else mkLambda `h .default t result
  let window := mkAppN (mkConst ``Window) c.pars
  return if isType then mkForall `v .default window result else mkLambda `v .default window result

private structure Entry where
  name : Name
  literals : Array Int
  deriving Inhabited

private def applyEarlier (e : Entry) (depth : Nat) (known : Std.HashMap Int Nat)
    (unit : Option Int := none) : CoreM Expr := do
  let mut proof := mkApp (mkConst e.name) (.bvar depth)
  for lit in e.literals do
    if unit == some lit then
      proof := mkApp proof (.bvar 0)
    else
      let some level := known[lit]? | throwError "Missing falsified literal {lit} in {e.name}"
      proof := mkApp proof (.bvar (depth-1-level))
  return proof

private def derive (c : Context) (earlier : Array Entry) (clause : Array Int)
    (data : Array String) : CoreM Expr := do
  if data.size % 2 != 1 then throwError "Malformed implication chain"
  let mut known : Std.HashMap Int Nat := {}
  for i in [:clause.size] do known := known.insert clause[i]! i
  let mut binds : Array (Expr × Expr) := #[]
  for j in [:data.size/2] do
    let index ← nat data[2*j+1]!
    let unit ← integer data[2*j+2]!
    let depth := clause.size+binds.size
    let body ← applyEarlier earlier[index]! (depth+1) known (some unit)
    let p := c.prop unit depth
    let proof := mkLambda `contr .default (c.complement unit depth) body
    let rhs := if unit>0 then mkApp2 (mkConst ``Classical.byContradiction) p proof else proof
    binds := binds.push (if unit>0 then p else mkNot p,rhs)
    known := known.insert (-unit) depth
  let last ← nat data[0]!
  let mut result ← applyEarlier earlier[last]! (clause.size+binds.size) known
  for (t,p) in binds.toList.reverse do result := mkLet `u t p result
  return close c clause result false

private def reconstruct (name : Name) (data : String) : CoreM Unit := do
  let lines := (data.splitOn "\n").filter (!·.trim.isEmpty)
  let hd := numbers lines.head!
  let pars := #[mkNatLit (← nat hd[0]!),mkNatLit (← nat hd[1]!),
                toExpr ((← nat hd[2]!) != 0)]
  let mut atoms := #[mkApp2 (mkConst ``Atom.col) (mkNatLit 0) (mkNatLit 0)]
  let mut earlier : Array Entry := #[]
  let falseE := mkConst ``False
  for s in lines.tail! do
    let leftRight := s.splitOn "|"
    let left := numbers leftRight.head!
    let fields := left.extract 1 left.size
    if left[0]! == "v" then
      atoms := atoms.push (← ctor atomNames fields)
    else
      let c : Context := ⟨pars,atoms⟩
      let right := numbers leftRight[1]!
      let base := left[0]! == "b"
      let args ← (if base then right else fields).mapM integer
      let declName := if args.isEmpty then name else name.str s!"line{earlier.size}"
      let type := close c args falseE true
      let proof ← if base then do
        let rule ← ctor ruleNames fields
        let trueProof := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``true)
        let b := mkAppN (mkConst ``rule_sound) (pars ++ #[.bvar 0,rule,trueProof])
        pure <| mkLambda `v .default (mkAppN (mkConst ``Window) pars) b
      else derive c earlier args right
      addDecl <| .thmDecl {name:=declName,levelParams:=[],type,value:=proof}
      earlier := earlier.push ⟨declName,args⟩
  unless earlier.back!.name == name && earlier.back!.literals.isEmpty do throwError "Missing empty clause"

elab "path_certificate " id:ident " from " path:str : command => do
  let n := (← getCurrNamespace) ++ id.getId
  let src : System.FilePath := ← getFileName
  let contents ← IO.FS.readFile (src.parent.getD "." / path.getString)
  liftCoreM <| reconstruct n contents

end PathThreshold.Trace
