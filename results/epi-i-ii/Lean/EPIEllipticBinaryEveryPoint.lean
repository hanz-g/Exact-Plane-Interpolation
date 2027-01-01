import EPIEllipticBinaryNonzeroPair
import EPIEllipticBinaryAdaptedSection

/-! The section determined by the two descent relations is nowhere zero over the Laurent field. No integrality or residue condition on the point is needed. -/
namespace EPI.Elliptic.Binary
noncomputable section
set_option autoImplicit false
open PowerSeries Filter Topology
open scoped LaurentSeries PowerSeries.WithPiTopology Classical
variable {K : Type*} [Field K]
attribute [local instance] discreteK discreteK'
variable {f g : ℤ → PowerSeries K}
local notation "L₀" => LaurentSeries K
variable {t n m : ℕ} {a b : ℤ} {F G : ℤ → PowerSeries K}
variable {h N : ℤ} {R : (LaurentSeries K)ˣ} {A : Fin (n+1) → ℤ → LaurentSeries K}
variable {Z : Fin 2 → ℤ → LaurentSeries K}
variable {Y : (LaurentSeries K)ˣ} {r : ℤ} {u : ℤ → LaurentSeries K}


theorem seed_at_any (Y : L₀ˣ) (q : 0 < t) (a : L₀) :
    let B := wave (n:=1) 1 Y (a • seed K t)
    constantCoeff (B 0) = a * (Y.val * fibrePair t Y 1) ∧
    constantCoeff (B 1) = a * -(Y.val * fibrePair t Y 0) := by
  intro B
  have l (d : ℤ) : moment 1 Y d 0 = Y.val * Y.val ^ d := by
    simp [moment,zpow_add₀ Y.ne_zero,mul_comm]
  constructor
  · unfold B;rw [← coeff_zero_eq_constantCoeff_apply,wave,coeff_mk]
    apply HasSum.tsum_eq
    apply (((fibre_summable q Y 1).hasSum.mul_left Y.val).mul_left a).congr_fun
    intro d
    simp [l,fibreTerm,seed,mul_assoc,mul_left_comm]
  unfold B;rw [← coeff_zero_eq_constantCoeff_apply,wave,coeff_mk]
  apply HasSum.tsum_eq
  apply (((fibre_summable q Y 0).hasSum.mul_left Y.val).neg.mul_left a).congr_fun
  intro d
  simp [l,fibreTerm,seed,mul_assoc,mul_left_comm]

theorem SectionRule.nowhere_zero (a : SectionRule t Z) (z : Z ≠ 0)
    (Y : L₀ˣ) (q : 0 < t) :
    ∃ i, constantCoeff (wave (n:=1) 1 Y Z i) ≠ 0 := by
  obtain ⟨r,e,_⟩ := a.unique
  have h : r ≠ 0 := fun g => z (by rw [e,g,zero_smul])
  rw [e]
  obtain ⟨u,v⟩ := seed_at_any Y q r
  rcases pair_nowhere_zero q Y with n|n
  · exact ⟨1,v.symm ▸ mul_ne_zero h (neg_ne_zero.mpr (mul_ne_zero Y.ne_zero n))⟩
  exact ⟨0,u.symm ▸ mul_ne_zero h (mul_ne_zero Y.ne_zero n)⟩

end
end EPI.Elliptic.Binary
