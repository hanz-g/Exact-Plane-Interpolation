import BiranIIOriginalClusterNearStrictRows
import BiranIINativeOriginalMovingDirectionWeightedPrincipalFrame
import EPI.AsymptoticCharts

/-! Actual original full marked roster under a change of quartet
chamber/parity. Aligned quartets have the same three actual rays in
one affine finite-slope coordinate. Their normalized native mark
morphisms coincide in the very same selected blowup charts, including
the potentially vertical original coordinate direction. This is a
marking statement, not merely equality of plane row ranks. -/
namespace BiranII.OriginalClusterAlignedNativeRoster
open AlgebraicGeometry CategoryTheory
open EPIOneMarkedRees EPI.MarkedCenter EPI.CobleReesSeparatorCut
open EPI.Quartet EPI.Quartet.Cluster EPI.Quartet.Conic
open BiranII.NativeOriginalMovingDirectionWeightedPrincipalFrame
open BiranII.OriginalMovingDirectionProjectivePlaneFirstChart
open BiranII.OriginalMovingDirectionGlobalSelectedPivot
open BiranII.OriginalMovingDirectionDistinctNearRoster
open BiranII.OriginalClusterNearStrictRows
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w z
variable {k : Type u} [Field k]

private theorem along_original_native_normalization
    (σ t : k) (a b : k × k) (h : Along σ t a b) :
    originalNearPivot (b-a) = originalNearPivot (1+σ*t,t) ∧
    originalNearSlope (b-a) = originalNearSlope (1+σ*t,t) := by
  classical
  have h₂ : (b-a).2 = width σ a b*t := h.equation
  have h₁ : (b-a).1 = width σ a b*(1+σ*t) := by
    have hEq := h.equation
    change b.1-a.1 = width σ a b*(1+σ*t)
    unfold width xcoord at hEq ⊢
    linear_combination σ*hEq
  by_cases hX : 1+σ*t = 0
  · have hZ : (b-a).1 = 0 := by rw [h₁,hX,mul_zero]
    constructor
    · exact (show originalNearPivot (b-a) = 1 from ite_eq_left hZ).trans
        (show originalNearPivot (1+σ*t,t) = 1 from ite_eq_left hX).symm
    · exact (show originalNearSlope (b-a) = 0 from ite_eq_left hZ).trans
        (show originalNearSlope (1+σ*t,t) = 0 from ite_eq_left hX).symm
  · have hN : (b-a).1 ≠ 0 := by
      rw [h₁]
      exact mul_ne_zero h.nonzero hX
    constructor
    · exact (show originalNearPivot (b-a) = 0 from ite_eq_right hN).trans
        (show originalNearPivot (1+σ*t,t) = 0 from ite_eq_right hX).symm
    · have hL : originalNearSlope (b-a) = (b-a).2/(b-a).1 := ite_eq_right hN
      have hR : originalNearSlope (1+σ*t,t) = t/(1+σ*t) := ite_eq_right hX
      rw [hL,hR,h₁,h₂]
      exact mul_div_mul_left _ _ h.nonzero

private theorem chart_original_ray_normalization
    (o : Cluster k) (σ x y z : k) (h : EPI.Quartet.Asymptotic.chart o σ x y z)
    (i : Fin 3) :
    let t := if i=0 then x else if i=1 then y else z
    originalNearPivot (originalClusterRayRoster o i) = originalNearPivot (1+σ*t,t) ∧
    originalNearSlope (originalClusterRayRoster o i) = originalNearSlope (1+σ*t,t) := by
  classical
  change Directions o.v σ x y z o.a o.b o.c o.d at h
  fin_cases i
  · simpa [originalClusterRayRoster] using along_original_native_normalization σ x o.a o.b h.first
  · simpa [originalClusterRayRoster] using along_original_native_normalization σ y o.a o.c h.second
  · have h₃ := h.third
    by_cases hStar : o.v.core.star = true
    · rw [ite_eq_left hStar] at h₃
      simpa [originalClusterRayRoster,originalClusterThirdRay,hStar] using
        along_original_native_normalization σ z o.a o.d h₃
    · rw [ite_eq_right hStar] at h₃
      simpa [originalClusterRayRoster,originalClusterThirdRay,hStar] using
        along_original_native_normalization σ z o.b o.c h₃

variable {I : Type w} [Fintype I] {J : Type z} [Fintype J]
attribute [local instance] MvPolynomial.gradedAlgebra

theorem actual_original_aligned_cluster_same_native_ray_marks
    (p : I ⊕ J → k × k) (j : I ⊕ J) (s : R k)
    (a : Fin 2 → BiranII.actualReesIndex (center p))
    (e : ∀ i, Cut (center p) (a i) s ≃+* NativeSelectedCutRing (p j) i s)
    (hKeep : MvPolynomial.eval (markCoordinate (p j)) s ≠ 0)
    (c o : Cluster k) (hAligned : EPI.Quartet.Asymptotic.aligned c o)
    (i : Fin 3) :
    originalSelectedNearRayMark p j s a e hKeep (originalClusterRayRoster c i) =
      originalSelectedNearRayMark p j s a e hKeep (originalClusterRayRoster o i) := by
  obtain ⟨σ,x,y,z,hc,ho⟩ := hAligned
  obtain ⟨hpc,hsc⟩ := chart_original_ray_normalization c σ x y z hc i
  obtain ⟨hpo,hso⟩ := chart_original_ray_normalization o σ x y z ho i
  unfold originalSelectedNearRayMark
  exact congrArg₂ (fun (b : Fin 2) (t : k) =>
    originalGlobalSelectedDirectionMark p j b s (a b) (e b) hKeep t)
    (hpc.trans hpo.symm) (hsc.trans hso.symm)

theorem actual_original_aligned_clusters_same_native_full_roster
    (p : I ⊕ J → k × k) (c o : J → Cluster k)
    (s : J → R k)
    (a : ∀ _j : J, Fin 2 → BiranII.actualReesIndex (center p))
    (e : ∀ (j : J) (i : Fin 2), Cut (center p) (a j i) (s j) ≃+*
      NativeSelectedCutRing (p (.inr j)) i (s j))
    (hKeep : ∀ j, MvPolynomial.eval (markCoordinate (p (.inr j))) (s j) ≠ 0)
    (hAligned : ∀ j, EPI.Quartet.Asymptotic.aligned (c j) (o j)) :
    let near (O : J → Cluster k) (r : J × Fin 3) :=
      originalSelectedNearRayMark p (.inr r.1) (s r.1) (a r.1) (e r.1)
        (hKeep r.1) (originalClusterRayRoster (O r.1) r.2)
    near c = near o := by
  intro near
  funext r
  exact actual_original_aligned_cluster_same_native_ray_marks p (.inr r.1) (s r.1)
    (a r.1) (e r.1) (hKeep r.1) (c r.1) (o r.1) (hAligned r.1) r.2

end
end BiranII.OriginalClusterAlignedNativeRoster
