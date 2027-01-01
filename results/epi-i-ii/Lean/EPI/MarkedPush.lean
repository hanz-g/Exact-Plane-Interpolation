import EPI.AffinePush
import EPI.ActualMarked

/-! Products and intersections use the same ordered centers. The equality
on the base is in the type of actual scheme-theoretic ideal sheaves. -/
namespace EPI.MarkedCenter
open BiranII EPIOneMarkedRees EPI.ChartExtension EPI.PolynomialJet AlgebraicGeometry
noncomputable section
set_option autoImplicit false
variable {K ι : Type*} [Field K] [Fintype ι] (n : ι → ℕ) (p : ι → K × K)
  (hp : Function.Injective p)
include hp

theorem center_prod : center p = ∏ i, markedIdeal (p i) := by
  rw [Ideal.prod_eq_iInf_of_pairwise_isCoprime]
  · simp [center]
  · exact fun _ _ _ _ h => marked_coprime (hp.ne h)

theorem powers_prod : intersection n p = ∏ i, markedIdeal (p i) ^ n i := by
  rw [Ideal.prod_eq_iInf_of_pairwise_isCoprime]
  · simp [intersection]
  · exact fun _ _ _ _ h => powers_coprime n p hp h

theorem sheaf_prod :
    sheaf n p = ∏ i, (weighted (center p) (markedIdeal (p i))) ^ n i := by
  rw [sheaf,powers_prod n p hp,weighted_prod]

theorem pushforward :
    (sheaf n p).map (reesProjToBaseSpec (center p)) = baseIdeal (intersection n p) :=
  weighted_push (center p) (intersection n p) (coefficient_iff n p hp)

theorem pushforward_product :
    (∏ i, (weighted (center p) (markedIdeal (p i))) ^ n i).map
      (reesProjToBaseSpec (center p)) = baseIdeal (∏ i, markedIdeal (p i) ^ n i) := by
  rw [← sheaf_prod n p hp,← powers_prod n p hp,pushforward n p hp]

theorem map_comap :
    ((baseIdeal (intersection n p)).comap (reesProjToBaseSpec (center p))).map
      (reesProjToBaseSpec (center p)) = baseIdeal (intersection n p) := by
  have e : sheaf n p = (baseIdeal (intersection n p)).comap
      (reesProjToBaseSpec (center p)) := weighted_spec _ _
  rw [← e,pushforward n p hp]

end
end EPI.MarkedCenter
