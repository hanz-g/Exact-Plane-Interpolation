import EPI.CuspEliminate

/-! Small natural-number representatives for reduction modulo 169. These operations are related exactly to the quadratic coefficient algebra and are used only to evaluate the checked pivot recursion. -/
namespace EPI.Incidence.Coble.Cusp
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked

abbrev Digit := ℕ × ℕ

def raw (z : k₂) : Digit := (z.re.val,z.im.val)

def cut (a b : ℕ) := (a + (169 - b%169)) % 169

def cross (a b c d : Digit) : Digit :=
  (cut (a.1*b.1 + 2*a.2*b.2) (c.1*d.1 + 2*c.2*d.2),
   cut (a.1*b.2 + a.2*b.1) (c.1*d.2 + c.2*d.1))

def truncStep {n : ℕ} (M : Matrix (Fin (n+1)) (Fin (n+1)) Digit) :
    Matrix (Fin n) (Fin n) Digit :=
  Matrix.of fun i j => cross (M 0 0) (M i.succ j.succ) (M i.succ 0) (M 0 j.succ)

def good (x : Digit) : Bool := !(x.1%13 == 0 && x.2%13 == 0)

def finalBlock (M : Matrix (Fin 2) (Fin 2) Digit) : Bool :=
  (M 0 0 == (78,143)) && (M 0 1 == (26,0)) && (M 1 0 == (91,143)) && (M 1 1 == (143,0))

def check : (n : ℕ) → Matrix (Fin (n+2)) (Fin (n+2)) Digit → Bool
  | 0, M => finalBlock M
  | n+1, M => good (M 0 0) && check n (truncStep M)

def sample := block (digits (ZMod (13^2))) (7:k₂) 4 81

def readDigit (x : Digit) : k₂ := entry x.1 x.2

theorem read_raw (x : k₂) : readDigit (raw x) = x := by
  simp [readDigit,raw,entry]

theorem read_cut (a b : ℕ) :
    (cut a b : ZMod (13^2)) = (a:ZMod (13^2)) - b := by
  have q : b%169 ≤ 169 := (Nat.mod_lt _ (by decide : 0 < 169)).le
  change (cut a b : ZMod 169) = (a:ZMod 169) - b
  rw [cut,ZMod.natCast_mod,Nat.cast_add,Nat.cast_sub q,ZMod.natCast_mod,ZMod.natCast_self]
  ring

theorem read_cross (a b c d : Digit) :
    readDigit (cross a b c d) = readDigit a * readDigit b - readDigit c * readDigit d := by
  apply QuadraticAlgebra.ext <;>
    simp only [readDigit,cross,entry,read_cut,QuadraticAlgebra.re_sub,QuadraticAlgebra.re_mul,
      QuadraticAlgebra.im_sub,QuadraticAlgebra.im_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  ring

theorem read_step {n : ℕ} (M : Matrix (Fin (n+1)) (Fin (n+1)) Digit) :
    (truncStep M).map readDigit = step (M.map readDigit) :=
  Matrix.ext fun _ _ => read_cross _ _ _ _

theorem read_map {n : ℕ} (M : Matrix (Fin n) (Fin n) k₂) :
    (M.map raw).map readDigit = M :=
  Matrix.ext fun _ _ => read_raw _

end
end EPI.Incidence.Coble.Cusp
