import EPI.SexticFactors

/-! Part I §13.6, the monomial rectangle for remainder zero and u ≥ 0.
The rectangle uses all twenty branch positions. The two constant
matching rows per translate are held out for a separate kernel comparison. Column (i,j) denotes X^i z^j. -/
namespace EPI.Sextic.Sample
open Matrix
noncomputable section
set_option autoImplicit false
local instance : Fact (Nat.Prime 1021) := ⟨prime⟩

inductive Test where
  | opposite (a : Fin 2) (s : Bool) (r l : ℕ)
  | matchAt (a : Fin 2) (k : ℕ)

def tests (U L : ℕ) : List Test :=
  ((List.range U).flatMap fun r =>
    ([0,1] : List (Fin 2)).flatMap fun a =>
    [false,true].flatMap fun s =>
    (List.range (U-2*r)).map fun l => Test.opposite a s r l) ++
  (([0,1] : List (Fin 2)).flatMap fun a =>
    (List.range L).map fun k => Test.matchAt a (k+1))

def jet (a : F) (i j r l : ℕ) : F :=
  (j.choose r : F) * ((i+2*(j-r)).choose l : F) * (-a)^(i+2*(j-r)-l)

def factorAt (U : ℕ) (a : F) (v k : ℕ) : F :=
  a^v * c a ^ k / P.eval (-a) ^ U

def entry (H U : ℕ) (b : Fin 2 → Bool → F) (i j : ℕ) : Test → F
  | .opposite a s r l => jet (b a s) i j r l
  | .matchAt a k => (signed H i).coeff k *
      (factorAt U (b a false) (i+2*j) k - factorAt U (b a true) (i+2*j) k)

def rowWeight : Test → ℕ
  | .opposite _ _ r l => 2*r+l
  | .matchAt _ _ => 0

abbrev Col (H Q : ℕ) := Fin (H+1) × Fin (Q+1)
abbrev Row (U L : ℕ) := Fin (tests U L).length

variable {H Q U L : ℕ}

def weight (ij : Col H Q) : ℕ := ij.1.val + 2*ij.2.val

def base (H Q U L : ℕ) : Matrix (Row U L) (Col H Q) F :=
  .of fun a ij => entry H U (fun i s => anchor i s) ij.1.val ij.2.val ((tests U L).get a)

def complete (H Q U L : ℕ) : Matrix (Fin 5 × Row U L) (Col H Q) F :=
  .of fun a ij => entry H U (atBranch a.1) ij.1.val ij.2.val ((tests U L).get a.2)

theorem jet_scale (z a : F) (i j r l : ℕ) :
    z^(2*r+l) * jet (z*a) i j r l = z^(i+2*j) * jet a i j r l := by
  unfold jet
  by_cases h : j < r
  · simp [Nat.choose_eq_zero_of_lt h]
  by_cases e : i+2*(j-r) < l
  · simp [Nat.choose_eq_zero_of_lt e]
  rw [← mul_neg,mul_pow]
  have he : z^(2*r+l) * z^(i+2*(j-r)-l) = z^(i+2*j) := by
    rw [← pow_add,show 2*r+l+(i+2*(j-r)-l) = i+2*j by omega]
  rw [← he]
  ring

theorem factor_scale (U v k : ℕ) (g i s) :
    factorAt U (atBranch g i s) v k =
      roots g ^ v * factorAt U (anchor i s) v k := by
  rw [factorAt,factorAt,div_eq_mul_inv,div_eq_mul_inv,← inv_pow,← inv_pow,
    ← (factors g i s).1,← (factors g i s).2,← (factors_base i s).1,
    ← (factors_base i s).2,atBranch,mul_pow]
  ring

theorem entry_scale (H U i j : ℕ) (g) (e : Test) :
    roots g ^ rowWeight e * entry H U (atBranch g) i j e =
      roots g ^ (i+2*j) * entry H U (fun i s => anchor i s) i j e := by
  cases e with
  | opposite a s r l => exact jet_scale _ _ _ _ _ _
  | matchAt a k =>
    rw [rowWeight,pow_zero,one_mul,entry,entry,factor_scale,factor_scale]
    ring

abbrev Block (H Q U L k n : ℕ) := Orbit.Block (base H Q U L) weight 5 k n

theorem bound (b : Fin 5 → ℕ) (hb : ∀ k, Block H Q U L k.val (b k)) :
    ∑ k, b k ≤ (complete H Q U L).rank :=
  Orbit.assemble (base H Q U L) (complete H Q U L) weight roots
    (fun i j => roots_good.2 i j) roots_good.1 (fun g a => (g,a))
    (fun g a => roots g ^ rowWeight ((tests U L).get a))
    (fun g a ij => entry_scale H U ij.1.val ij.2.val g ((tests U L).get a)) b hb

end
end EPI.Sextic.Sample
