import EPIPaperICobleWBranchSeries

/-! A physical common-refinement coefficient map preserves the radius
and slope up to units when the same two ambient ideal generators have
already been compared on the genuine smaller chart. -/
noncomputable section
namespace EPIPaperI.CobleWeightedPowerSeriesReadback
open EPIPaperI.CobleWBranchSeries
open scoped Polynomial
set_option autoImplicit false
universe u v w
variable {R : Type u} [CommRing R] {S : Type v} [CommRing S] (K : Type w) [Field K]

theorem branch_transfer_generator_via_common_ring
    (D : WChartRing K) (F : R →+* Localization.Away D) (q : S →+* Localization.Away D)
    (j : R →+* S) (hF : F = q.comp j)
    (a : R) (r : S) (α : Sˣ) (hA : j a = (↑α : S)*r)
    (x : WChartRing K) (rad : (Localization.Away D)ˣ)
    (hR : F a = algebraMap (WChartRing K) (Localization.Away D) x*↑rad) :
    ∃ β : (Localization.Away D)ˣ,
      q r = algebraMap (WChartRing K) (Localization.Away D) x*↑β := by
  let α' := Units.map q.toMonoidHom α
  have h : (↑α' : Localization.Away D)*q r =
      algebraMap (WChartRing K) (Localization.Away D) x*↑rad := by
    have h' := hR
    rw [hF,RingHom.comp_apply,hA,map_mul] at h'
    exact h'
  refine ⟨rad*α'⁻¹,?_⟩
  calc
    q r = (↑α'⁻¹ : Localization.Away D)*((↑α' : Localization.Away D)*q r) := by
      rw [← mul_assoc,← Units.val_mul,inv_mul_cancel,Units.val_one,one_mul]
    _ = _ := by rw [h,Units.val_mul]; ac_rfl

theorem branch_transfer_pair_via_common_ring
    (a : K) (D : WChartRing K) (F : R →+* Localization.Away D)
    (q : S →+* Localization.Away D) (j : R →+* S) (hF : F = q.comp j)
    (u v : R) (r s : S) (α γ : Sˣ)
    (hU : j u = (↑α : S)*r) (hV : j v = (↑γ : S)*s)
    (rad slope : (Localization.Away D)ˣ)
    (hR : F u = algebraMap (WChartRing K) (Localization.Away D)
      (Y K-Polynomial.C (Polynomial.C a))*↑rad)
    (hS : F v = algebraMap (WChartRing K) (Localization.Away D)
      (Z K-(Y K)^2)*↑slope) :
    ∃ β δ : (Localization.Away D)ˣ,
      q r = algebraMap (WChartRing K) (Localization.Away D)
        (Y K-Polynomial.C (Polynomial.C a))*↑β ∧
      q s = algebraMap (WChartRing K) (Localization.Away D)
        (Z K-(Y K)^2)*↑δ := by
  obtain ⟨β,hβ⟩ := branch_transfer_generator_via_common_ring K D F q j hF u r α hU _ rad hR
  obtain ⟨δ,hδ⟩ := branch_transfer_generator_via_common_ring K D F q j hF v s γ hV _ slope hS
  exact ⟨β,δ,hβ,hδ⟩

end EPIPaperI.CobleWeightedPowerSeriesReadback
