import EPIWeightedBinarySubdiagonal
import EPIEllipticTaylorCriterion

/-! Coefficient test for the stabilizer of a weighted binary jet lattice. -/
namespace EPI.Elliptic
noncomputable section
set_option autoImplicit false
open Finset

open PowerSeries
variable {K : Type*} [Field K] {n i j p : ℕ} {m : ℕ → ℤ}
    {a b c d : PowerSeries K}

def Preserves (n : ℕ) (m : ℕ → ℤ) (a b c d : PowerSeries K) : Prop :=
  ∀ x, FlatJet n m x →
    FlatJet n m (fun i => coeff i (changeBinary n a b c d x))

theorem Preserves.entry (h : Preserves n m a b c d) (hi : i ≤ n) (hj : j ≤ n)
    (l : p+(m j).toNat ≤ (m i).toNat) :
    X^p ∣ coeff i (binaryLine c d^(n-j) * binaryLine a b^j) := by
  let x := fun k : ℕ => if k = j then (X:PowerSeries K)^(m j).toNat else 0
  have g : FlatJet n m x := by
    rw [flat_dvd]
    intro k _
    by_cases e : k = j
    · subst k; simp [x]
    simp [x,e]
  have r := (flat_dvd _).mp (h x g) i hi
  have f : changeBinary n a b c d x =
      binaryLine c d^(n-j) * binaryLine a b^j * C ((X:PowerSeries K)^(m j).toNat) := by
    unfold changeBinary
    rw [sum_eq_single j]
    · simp [x]
    · intro k _ e; simp [x,e]
    · intro e; exact False.elim (e (mem_range.mpr (by omega)))
  rw [f,coeff_mul_C] at r
  have q := (pow_dvd_pow X l).trans r
  rw [pow_add] at q
  exact (mul_dvd_mul_iff_right (pow_ne_zero _ X_ne_zero)).mp q

theorem Preserves.origin (h : Preserves n m a b c d)
    (t : (m n).toNat < (m 0).toNat) : constantCoeff b = 0 := by
  have g := h.entry (i:=0) (j:=n) (p:=1) (Nat.zero_le _) le_rfl (by omega)
  rw [pow_one, X_dvd_iff, coeff_zero_eq_constantCoeff] at g
  have u : constantCoeff b ^ n = 0 := by simpa [binaryLine] using g
  exact by_contradiction fun e => (pow_ne_zero n e) u

end
end EPI.Elliptic
