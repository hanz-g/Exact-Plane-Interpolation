import TauCeti.RingTheory.ReesAlgebra.Grading
import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization
import Mathlib.Tactic.Ring

/-! The actual restrictions on native Rees Proj overlaps satisfy the
usual projective ratio transitions over the coefficient ring. No
regularity or coefficient division is assumed. -/
namespace BiranII.OriginalFirstNativeReesOverlapRatios
open HomogeneousLocalization
set_option autoImplicit false
noncomputable section
universe u

variable {S : Type u} [CommRing S] (J : Ideal S)
variable {a b d : S} (ha : a ∈ J) (hb : b ∈ J) (hd : d ∈ J)

local notation "G" => (reesAlgebra.grade J)
local notation "m" h:arg => (reesAlgebra.monomialDegreeOne h)
local notation "gm" h:arg => (reesAlgebra.monomialDegreeOne_mem_grade h)

/-- The literal ratio of the named degree-one Rees elements, not
the fraction of their images in the residue field. -/
def firstNativeReesRatio : Away G (m ha) :=
  Away.mk G (gm ha) 1 (m hb) (by simpa only [one_nsmul] using gm hb)

/-- On the native overlap of the a and b charts, (b/a)(d/b)=d/a. -/
theorem actual_first_native_rees_overlap_ratio_mul :
    let f : reesAlgebra J := m ha
    let g : reesAlgebra J := m hb
    let l : Away G f →+* Away G (f * g) := awayMap G (gm hb) rfl
    let r : Away G g →+* Away G (f * g) := awayMap G (gm ha) (mul_comm f g)
    l (firstNativeReesRatio J ha hb) * r (firstNativeReesRatio J hb hd) =
      l (firstNativeReesRatio J ha hd) := by
  intro f g l r
  change awayMap G (gm hb) (rfl : (m ha * m hb) = m ha * m hb)
      (firstNativeReesRatio J ha hb) *
    awayMap G (gm ha) (mul_comm (m ha) (m hb)) (firstNativeReesRatio J hb hd) =
    awayMap G (gm hb) (rfl : (m ha * m hb) = m ha * m hb) (firstNativeReesRatio J ha hd)
  apply HomogeneousLocalization.val_injective
  simp only [firstNativeReesRatio, HomogeneousLocalization.val_mul,
    HomogeneousLocalization.awayMap_mk, HomogeneousLocalization.Away.val_mk, pow_one,
    Localization.mk_mul]
  apply Localization.mk_eq_mk_iff.mpr
  rw [Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [Submonoid.coe_one, Submonoid.coe_mul, one_mul]
  ring

theorem actual_first_native_rees_ratio_self : firstNativeReesRatio J ha ha = 1 := by
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.val_one]
  change Localization.mk (m ha)
    (⟨(m ha) ^ 1, by use 1⟩ : Submonoid.powers (m ha)) = 1
  simp only [pow_one, Localization.mk_self_mk]

theorem actual_first_native_rees_overlap_ratio_inv :
    let f : reesAlgebra J := m ha
    let g : reesAlgebra J := m hb
    let l : Away G f →+* Away G (f * g) := awayMap G (gm hb) rfl
    let r : Away G g →+* Away G (f * g) := awayMap G (gm ha) (mul_comm f g)
    l (firstNativeReesRatio J ha hb) * r (firstNativeReesRatio J hb ha) = 1 := by
  intro f g l r
  have h : l (firstNativeReesRatio J ha hb) * r (firstNativeReesRatio J hb ha) =
      l (firstNativeReesRatio J ha ha) :=
    actual_first_native_rees_overlap_ratio_mul J ha hb ha
  exact h.trans ((congrArg l (actual_first_native_rees_ratio_self J ha)).trans (map_one l))

end
end BiranII.OriginalFirstNativeReesOverlapRatios
