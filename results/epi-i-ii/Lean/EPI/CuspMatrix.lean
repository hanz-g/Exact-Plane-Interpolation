import EPI.CobleClassified

/-! The order-eight conditions at the first point remove exactly the lower 36 columns. The remaining quotient condition is supported in degree eight. -/
namespace EPI.Incidence.Coble.Cusp
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked

variable {R S : Type*} [CommRing R] [CommRing S]

def cols := (List.range 5).flatMap fun i => (List.range (9+i)).map fun j => (j,8+i-j)
def col (i : Fin 55) : ℕ × ℕ := cols.getD i.val (0,8)

def order : Fin 55 → Fin 55 := ![0,1,2,6,7,8,12,13,14,3,4,9,10,15,16,18,19,20,21,5,11,17,22,23,25,24,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,48,49,50,51,54,52,47,53]

def label (i : Fin 55) : RawRow :=
  (⟨i.val / 6 % 9 + 1,by omega⟩,(powers 3).getD (i.val % 6) (0,0))

def term (a b c : R) (u : ℕ × ℕ) : R :=
  if u.1+u.2 = 8 then a^4 * 16^u.1 - c * b^u.1 * (0:R)^u.2 else 0

def block (v : Ten → R × R) (a b c : R) : Matrix (Fin 55) (Fin 55) R :=
  Matrix.of fun i j =>
    if (order i).val = 54 then term a b c (col j) else hasse v (label (order i)) (col j)

def step {n : ℕ} (M : Matrix (Fin (n+1)) (Fin (n+1)) R) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => M 0 0 * M i.succ j.succ - M i.succ 0 * M 0 j.succ

theorem step_map {n : ℕ} (M : Matrix (Fin (n+1)) (Fin (n+1)) R) (f : R →+* S) :
    (step M).map f = step (M.map f) := by
  ext i j : 1
  simp only [step,Matrix.map_apply,Matrix.of_apply,map_mul,map_sub]

theorem block_map {v : Ten → R × R} {w : Ten → S × S} {f : R →+* S}
    (h : sends f v w) (a b c : R) :
    (block v a b c).map f = block w (f a) (f b) (f c) := by
  ext i j : 1
  simp only [block,Matrix.map_apply,Matrix.of_apply,term,hasse,apply_ite f,map_mul,map_pow,
    map_natCast,map_sub,map_zero,map_ofNat,(h _).1,(h _).2]

end
end EPI.Incidence.Coble.Cusp
