import BiranIIExhaust
import BiranIIProducts

/-! Jets of a polynomial function do not depend on its chosen
degree bound. A section over the punctured plane will have no
a priori fixed bound. -/
namespace BiranII
open Polynomial LinearMap
noncomputable section
variable {K ι : Type*} [Field K] [Infinite K] {d e : ℕ}
  (n : ι → ℕ) (q : ι → K × K)

theorem difference_jet (c : Lower K d) (b : Lower K e) :
    atSites n q d c = atSites n q e b ↔
    ∀ i, vanishes (n i) (q i) (planeValue c - planeValue b) := by
  constructor
  · intro he i w
    refine ⟨planeLine (q i) w c - planeLine (q i) w b,fun t => ?_, X_pow_dvd_iff.mpr ?_⟩
    · rw [eval_sub,planeLine_eval,planeLine_eval,Pi.sub_apply]
    intro j hj
    have a : truncatedJet (q i) (n i) d c = truncatedJet (q i) (n i) e b :=
      congrFun he i
    rw [coeff_sub,planeLine_coeff (q i) w c (n i) ⟨j,hj⟩,a,
      planeLine_coeff (q i) w b (n i) ⟨j,hj⟩,sub_self]
  intro h
  funext i j
  rw [← sub_eq_zero]
  apply (hom_zero_iff _).mpr
  intro w
  obtain ⟨P,hP,hx⟩ := h i w
  have eq : planeLine (q i) w c - planeLine (q i) w b = P := by
    apply Polynomial.funext
    intro t
    rw [eval_sub,planeLine_eval,planeLine_eval,hP,Pi.sub_apply]
  have g := X_pow_dvd_iff.mp hx _ j.isLt
  rw [← eq,coeff_sub,planeLine_coeff (q i) w c (n i) j,
    planeLine_coeff (q i) w b (n i) j] at g
  change valueMap K j.val w _ = 0
  rw [map_sub]
  exact g

theorem same_polynomial_jet (c : Lower K d) (b : Lower K e)
    (h : planeValue c = planeValue b) : atSites n q d c = atSites n q e b := by
  rw [difference_jet,h,sub_self]
  exact fun i => vanishes_zero _ _

end
end BiranII
