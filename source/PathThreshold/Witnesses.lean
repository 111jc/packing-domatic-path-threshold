import PathThreshold.Model

namespace PathThreshold
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def r1 : Array Nat := #[1]
def g1 : Array Nat := #[0]
theorem yes1 : Admits 1 1 1 :=
  ⟨(r1.getD · 0), (g1.getD · 0), by decide +kernel⟩

def r2 : Array Nat := #[1,2]
def g2 : Array Nat := #[0,1]
theorem yes2 : Admits 2 2 2 :=
  ⟨(r2.getD · 0), (g2.getD · 0), by decide +kernel⟩

def r3 : Array Nat := #[3,1,2]
def g3 : Array Nat := #[0,1,2]
theorem yes3 : Admits 3 3 3 :=
  ⟨(r3.getD · 0), (g3.getD · 0), by decide +kernel⟩

def r4 : Array Nat := #[4,1,2,3,1]
def g4 : Array Nat := #[1,0,2,3,0]
theorem yes4 : Admits 5 4 4 :=
  ⟨(r4.getD · 0), (g4.getD · 0), by decide +kernel⟩

def r5 : Array Nat := #[3,1,2,5,4,2,1,3]
def g5 : Array Nat := #[1,0,2,3,4,0,2,1]
theorem yes5 : Admits 8 5 5 :=
  ⟨(r5.getD · 0), (g5.getD · 0), by decide +kernel⟩

def r6 : Array Nat := #[1,4,2,3,6,5,4,2,1,3]
def g6 : Array Nat := #[0,2,1,3,4,5,0,1,3,2]
theorem yes6 : Admits 10 6 6 :=
  ⟨(r6.getD · 0), (g6.getD · 0), by decide +kernel⟩

def r7 : Array Nat := #[1,5,2,3,4,7,6,5,3,2,1,4]
def g7 : Array Nat := #[0,2,1,3,4,5,6,0,1,2,4,3]
theorem yes7 : Admits 12 7 7 :=
  ⟨(r7.getD · 0), (g7.getD · 0), by decide +kernel⟩

def r8 : Array Nat := #[1,6,2,3,4,5,7,8,6,4,3,2,1,5]
def g8 : Array Nat := #[0,3,1,2,4,5,6,7,0,1,2,4,5,3]
theorem yes8 : Admits 14 8 8 :=
  ⟨(r8.getD · 0), (g8.getD · 0), by decide +kernel⟩

def r9 : Array Nat := #[8,1,2,3,4,5,6,7,9,4,8,1,3,6,5,2,7,4,9,8,6,5,4,3,2,1,7]
def g9 : Array Nat := #[3,0,1,2,4,5,6,7,8,1,0,1,3,2,4,7,5,3,6,1,7,8,0,4,3,5,2]
theorem yes9 : Admits 27 9 9 :=
  ⟨(r9.getD · 0), (g9.getD · 0), by decide +kernel⟩

def r10 : Array Nat := #[9,1,2,3,4,5,6,7,8,4,10,5,9,3,1,2,7,4,6,5,8,10,9,3,7,6,5,4,3,2,1,8]
def g10 : Array Nat := #[4,0,1,2,3,5,6,7,8,1,9,2,0,4,7,7,3,2,6,8,1,5,4,0,7,9,2,3,8,0,1,6]
theorem yes10 : Admits 32 10 10 :=
  ⟨(r10.getD · 0), (g10.getD · 0), by decide +kernel⟩

def r11 : Array Nat := #[9,1,2,3,4,5,6,7,8,4,10,11,9,6,5,4,2,8,3,7,5,6,9,11,10,4,8,7,6,5,4,3,2,1,9]
def g11 : Array Nat := #[4,0,1,2,3,5,6,7,8,1,9,10,0,2,3,5,8,4,2,6,3,5,7,1,8,2,9,0,10,3,6,5,2,7,4]
theorem yes11 : Admits 35 11 11 :=
  ⟨(r11.getD · 0), (g11.getD · 0), by decide +kernel⟩

end PathThreshold
