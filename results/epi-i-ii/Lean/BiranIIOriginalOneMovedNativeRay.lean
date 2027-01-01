import BiranIIOriginalSelectedDirectionReciprocal
import BiranIIOriginalPrescribedNativeRayRoster

/-! Move exactly one original first-direction mark on its actual selected
exceptional chart (including a formerly vertical mark). The other two
native marked morphisms of this quartet stay identical, for any diagram
branch. This realizes the genuine one-parameter motion used in §11.1. -/
namespace BiranII.OriginalOneMovedNativeRay
open AlgebraicGeometry CategoryTheory
open EPIOneMarkedRees EPI.MarkedCenter EPI.CobleReesSeparatorCut
open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPI.Incidence.Coble.PlaneBlowup
open EPI.Quartet EPI.Quartet.Cluster
open BiranII.NativeOriginalMovingDirectionPrincipalChart
open BiranII.NativeOriginalMovingDirectionWeightedPrincipalFrame
open BiranII.OriginalMovingDirectionProjectivePlaneFirstChart
open BiranII.OriginalMovingDirectionGlobalSelectedPivot
open BiranII.OriginalMovingDirectionDistinctNearRoster
open BiranII.OriginalClusterNearStrictRows
open BiranII.OriginalSelectedDirectionReciprocal BiranII.OriginalPrescribedNativeRayRoster
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w
variable {k : Type u} [Field k] {ι : Type w} [Fintype ι]
attribute [local instance] MvPolynomial.gradedAlgebra

def actualOriginalMovingRay (i : Fin 2) (t : k) : k × k :=
  if i=0 then (1,t) else (t,1)

private theorem moving_ray_ne_zero (i : Fin 2) (t : k) : actualOriginalMovingRay i t ≠ 0 := by
  fin_cases i <;> simp [actualOriginalMovingRay]

theorem actual_original_moving_ray_native_mark
    (p : ι → k × k) (j : ι) (s : R k)
    (a : Fin 2 → actualReesIndex (center p))
    (e : ∀ i, Cut (center p) (a i) s ≃+* NativeSelectedCutRing (p j) i s)
    (hCoe : ∀ i f, e i (coefficient (center p) (a i) s f) = nativeSelectedCutBaseCoeff (p j) i s f)
    (hKeep : MvPolynomial.eval (markCoordinate (p j)) s ≠ 0)
    (hRatio : ∀ i : Fin 2, e i (includeChart (center p) (a i) s
        (reesChartRatio (center p) (a i) (a i.rev))) =
      localizedDirectionCoefficient (p j) i (nativeCoeff (p j) i s) (slope (p j) i))
    (i : Fin 2) (t : k) :
    originalSelectedNearRayMark p j s a e hKeep (actualOriginalMovingRay i t) =
      originalGlobalSelectedDirectionMark p j i s (a i) (e i) hKeep t := by
  classical
  have hAt (d : k × k) (i : Fin 2) (u : k)
      (hp : originalNearPivot d = i) (hs : originalNearSlope d = u) :
      originalSelectedNearRayMark p j s a e hKeep d =
        originalGlobalSelectedDirectionMark p j i s (a i) (e i) hKeep u :=
    congrArg₂ (fun (b : Fin 2) (x : k) =>
      originalGlobalSelectedDirectionMark p j b s (a b) (e b) hKeep x) hp hs
  fin_cases i
  · change originalSelectedNearRayMark p j s a e hKeep (1,t) = _
    exact hAt (1,t) 0 t (ite_eq_right one_ne_zero)
      ((show originalNearSlope ((1,t) : k × k) = t/1 from ite_eq_right one_ne_zero).trans (div_one t))
  · change originalSelectedNearRayMark p j s a e hKeep (t,1) = _
    by_cases ht : t=0
    · subst t
      exact hAt (0,1) 1 0 (ite_eq_left rfl) (ite_eq_left rfl)
    · have h := hAt (t,1) 0 t⁻¹ (ite_eq_right ht)
        ((show originalNearSlope ((t,1) : k × k) = 1/t from ite_eq_right ht).trans (one_div t))
      exact h.trans (actual_original_selected_direction_reciprocal_mark p j s a e hCoe hKeep hRatio t ht).symm

theorem actual_original_one_moved_native_ray [CharZero k]
    (p : ι → k × k) (j : ι) (s : R k)
    (a : Fin 2 → actualReesIndex (center p))
    (e : ∀ i, Cut (center p) (a i) s ≃+* NativeSelectedCutRing (p j) i s)
    (hCoe : ∀ i f, e i (coefficient (center p) (a i) s f) = nativeSelectedCutBaseCoeff (p j) i s f)
    (hKeep : MvPolynomial.eval (markCoordinate (p j)) s ≠ 0)
    (hRatio : ∀ i : Fin 2, e i (includeChart (center p) (a i) s
        (reesChartRatio (center p) (a i) (a i.rev))) =
      localizedDirectionCoefficient (p j) i (nativeCoeff (p j) i s) (slope (p j) i))
    (o : Cluster k) (r₀ : Fin 3) (v : Diagram) (t : k) :
    let i := originalNearPivot (originalClusterRayRoster o r₀)
    let m := originalGlobalSelectedDirectionMark p j i s (a i) (e i) hKeep t
    let mark (c : Cluster k) (r : Fin 3) :=
      originalSelectedNearRayMark p j s a e hKeep (originalClusterRayRoster c r)
    (∀ r, r ≠ r₀ → m (⊥ : PrimeSpectrum k) ≠ mark o r (⊥ : PrimeSpectrum k)) →
    ∃ c : Cluster k, c.v = v ∧ mark c r₀ = m ∧ ∀ r, r ≠ r₀ → mark c r = mark o r := by
  classical
  intro i m mark hApart
  let D (r : Fin 3) := if r=r₀ then actualOriginalMovingRay i t else originalClusterRayRoster o r
  have hOldNonzero (r : Fin 3) : originalClusterRayRoster o r ≠ 0 := by
    intro he
    let l : Fin 3 := if r=0 then 1 else 0
    have hNe : r ≠ l := by by_cases h : r=0 <;> simp [l,h]
    have hD := actual_original_cluster_ray_roster_nonparallel o r l hNe
    apply hD
    rw [he]
    simp
  have hD₀ (r : Fin 3) : D r ≠ 0 := by
    by_cases h : r=r₀
    · rw [show D r = actualOriginalMovingRay i t from ite_eq_left h]
      exact moving_ray_ne_zero i t
    · rw [show D r = originalClusterRayRoster o r from ite_eq_right h]
      exact hOldNonzero r
  let M (r : Fin 3) := originalSelectedNearRayMark p j s a e hKeep (D r)
  have hM₀ : M r₀ = m := by
    change originalSelectedNearRayMark p j s a e hKeep (D r₀) = _
    rw [show D r₀ = actualOriginalMovingRay i t from ite_eq_left rfl]
    exact actual_original_moving_ray_native_mark p j s a e hCoe hKeep hRatio i t
  have hM (r : Fin 3) (hr : r≠r₀) : M r = mark o r := by
    change originalSelectedNearRayMark p j s a e hKeep (D r) = _
    rw [show D r = originalClusterRayRoster o r from ite_eq_right hr]
  have hDD (r l : Fin 3) (h : r≠l) : (D r).1*(D l).2-(D r).2*(D l).1 ≠ 0 := by
    by_cases hr : r=r₀
    · subst r
      intro hz
      have hEqual : M r₀ = M l :=
        actual_original_parallel_near_ray_mark p j s a e hKeep _ _ (hD₀ r₀) (hD₀ l) hz
      exact hApart l h.symm (congrArg (fun f => f (⊥ : PrimeSpectrum k))
        (hM₀.symm.trans (hEqual.trans (hM l h.symm))))
    · by_cases hl : l=r₀
      · subst l
        intro hz
        have hEqual : M r = M r₀ :=
          actual_original_parallel_near_ray_mark p j s a e hKeep _ _ (hD₀ r) (hD₀ r₀) hz
        exact hApart r h (congrArg (fun f => f (⊥ : PrimeSpectrum k))
          (hM₀.symm.trans (hEqual.symm.trans (hM r h))))
      · have hOld := actual_original_cluster_ray_roster_nonparallel o r l h
        simpa only [D,ite_eq_right hr,ite_eq_right hl] using hOld
  obtain ⟨c,hc,hC⟩ := actual_original_prescribed_native_three_ray_roster p j s a e hKeep
    v o D hD₀ hDD
  exact ⟨c,hc,(hC r₀).trans hM₀,fun r hr => (hC r).trans (hM r hr)⟩

end
end BiranII.OriginalOneMovedNativeRay
