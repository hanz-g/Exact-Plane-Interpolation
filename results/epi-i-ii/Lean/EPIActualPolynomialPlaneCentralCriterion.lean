import EPIPaperICentralSequenceCriterion
import EPIPaperIFiniteStripReduction
import EPIActualPolynomialPlaneStripCriterion

/-! §§2, 3 and 9 on a single ordinary ten-point surface. The
smoothing supplying the matrix comparison is independent of the
very general marking on the target. The matrix hypothesis and
the finite remainder are kept separate. -/
namespace EPI.ActualPolynomialPlaneOrdinaryHZeroAllSystems
open BiranII EPIShared.ActualAtSitesMatrix EPI.Directional
open EPI.Ten EPI.Ten.Nagata EPI.TenSmall EPI.Sextic
open EPI.Incidence.Coble.SmoothingWithArcs
set_option autoImplicit false
noncomputable section
universe u
variable {k : Type u} [Field k] [CharZero k] {p : Fin 10 → k × k}

def conclusions (p : Fin 10 → k × k) : Prop :=
  (∃ δ : ℝ, 0 < δ ∧ (∃ R, exactThroughout k (closedCap equalUnit δ) R) ∧
    ∀ w ∈ closedCap equalUnit δ, StrictlyNef p 1 w ∧ (1,w) ∈ frontier (nefCone p) ∧
      1 - (∑ i, w i^2) = 0) ∧
  StrictlyNef p (Real.sqrt 10) (fun _ => 1) ∧
  ∃ M : ℕ, exactAfter M ∧ (FullAt p ↔ smallStrip M) ∧
    ∀ d m : ℕ, (M ≤ m ∨ ¬ Strip d m) →
      planeDim (orders m) p (d+1) = (χ d m).toNat ∧
      ∀ r, OrdinaryTenProfile k p d (orders m) r → EqualAnswer p d m r

theorem TenPointSystems.of_sequence (v : TenPointSystems k p)
    (s : sequenceRank equalUnit) : conclusions p := by
  obtain ⟨U,a,h⟩ := (equal_cone_iff k).mp s
  obtain ⟨M,g,t,b⟩ := finite_reduction s
  have r : FullAt p ↔ AllEqual := by
    refine ⟨fun l d m => (v.minimum.minimum _ _).symm.trans (l d m).1,?_⟩
    intro l d m
    have j := (v.minimum.minimum _ _).trans (l d m)
    exact ⟨j,fun _ => v.transfer j⟩
  refine ⟨equal_cap h a v.minimum.minimum,real_strict t v.minimum,M,g,r.trans b,?_⟩
  intro d m l
  have j : planeDim (orders m) p (d+1) = (χ d m).toNat := by
    rcases l with l|l
    · exact (v.minimum.minimum _ _).trans (g m l d)
    exact Nagata.off_strip t v.minimum l
  exact ⟨j,fun _ => v.transfer j⟩

open EPI.Incidence.Marked EPI.Incidence.Coble.LocalDisk

theorem central_criterion :
    ∃ v f s P Z, ∃ h : LocalModel (embed ℂ) v f s P Z,
      CentralComparison h.fast_smooth.actual h.smooth.actual ∧
      (centralTail h.fast_smooth.actual h.smooth.actual →
        ∀ (k : Type u) [Field k] [CharZero k] (p : Fin 10 → k × k),
          TenPointSystems k p → conclusions p) := by
  obtain ⟨v,f,s,P,Z,h⟩ := complex_model
  exact ⟨v,f,s,P,Z,h,central_on h,
    fun g _ _ _ _ t => t.of_sequence (central_sequence (central_on h) g)⟩

end
end EPI.ActualPolynomialPlaneOrdinaryHZeroAllSystems
