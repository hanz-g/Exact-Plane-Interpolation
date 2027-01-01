import BiranIIOriginalClusterNearStrictRows
import EPI.AsymptoticCharts
import BiranIINativeOriginalMovingDirectionWeightedPrincipalFrame

/-! Prescribe three actual nearby projective directions on the same
original first blowup. The original Conic/SplitPencil construction is
now read at its native marked morphisms, not just its plane rows.
All three marked arrows are independent of the prescribed chamber. -/
namespace BiranII.OriginalPrescribedNativeRayRoster
open AlgebraicGeometry CategoryTheory Filter
open EPIOneMarkedRees EPI.MarkedCenter EPI.CobleReesSeparatorCut
open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPI.Quartet EPI.Quartet.Cluster EPI.Quartet.Conic EPI.Quartet.SplitPencil
open EPI.PlaneLine
open BiranII.NativeOriginalMovingDirectionWeightedPrincipalFrame
open BiranII.OriginalMovingDirectionProjectivePlaneFirstChart
open BiranII.OriginalMovingDirectionGlobalSelectedPivot
open BiranII.OriginalMovingDirectionDistinctNearRoster
open BiranII.OriginalClusterNearStrictRows
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w
variable {k : Type u} [Field k] {ι : Type w} [Fintype ι]
attribute [local instance] MvPolynomial.gradedAlgebra

theorem actual_original_parallel_near_ray_mark
    (p : ι → k × k) (j : ι) (s : R k)
    (a : Fin 2 → actualReesIndex (center p))
    (e : ∀ i, Cut (center p) (a i) s ≃+* NativeSelectedCutRing (p j) i s)
    (hKeep : MvPolynomial.eval (markCoordinate (p j)) s ≠ 0)
    (d f : k × k) (hd : d ≠ 0) (hf : f ≠ 0)
    (hdet : d.1*f.2-d.2*f.1 = 0) :
    originalSelectedNearRayMark p j s a e hKeep d =
      originalSelectedNearRayMark p j s a e hKeep f := by
  classical
  have hCross : d.1*f.2 = d.2*f.1 := sub_eq_zero.mp hdet
  have h₁ : d.1 = 0 ↔ f.1 = 0 := by
    constructor
    · intro h
      have hd₂ : d.2 ≠ 0 := fun h₂ => hd (Prod.ext h h₂)
      have hZ : d.2*f.1 = 0 := by rw [← hCross,h,zero_mul]
      exact (mul_eq_zero.mp hZ).resolve_left hd₂
    · intro h
      have hf₂ : f.2 ≠ 0 := fun h₂ => hf (Prod.ext h h₂)
      have hZ : d.1*f.2 = 0 := by rw [hCross,h,mul_zero]
      exact (mul_eq_zero.mp hZ).resolve_right hf₂
  have hPivot : originalNearPivot d = originalNearPivot f := by
    by_cases hn : d.1 = 0
    · exact (show originalNearPivot d = 1 from ite_eq_left hn).trans
        (show originalNearPivot f = 1 from ite_eq_left (h₁.mp hn)).symm
    · have hn' : f.1 ≠ 0 := fun h => hn (h₁.mpr h)
      exact (show originalNearPivot d = 0 from ite_eq_right hn).trans
        (show originalNearPivot f = 0 from ite_eq_right hn').symm
  have hSlope : originalNearSlope d = originalNearSlope f := by
    by_cases hn : d.1 = 0
    · exact (show originalNearSlope d = 0 from ite_eq_left hn).trans
        (show originalNearSlope f = 0 from ite_eq_left (h₁.mp hn)).symm
    · have hn' : f.1 ≠ 0 := fun h => hn (h₁.mpr h)
      have hRat : d.2/d.1 = f.2/f.1 :=
        (div_eq_div_iff hn hn').mpr (hCross.symm.trans (mul_comm _ _))
      exact (show originalNearSlope d = d.2/d.1 from ite_eq_right hn).trans
        (hRat.trans (show originalNearSlope f = f.2/f.1 from ite_eq_right hn').symm)
  unfold originalSelectedNearRayMark
  exact congrArg₂ (fun (b : Fin 2) (t : k) =>
    originalGlobalSelectedDirectionMark p j b s (a b) (e b) hKeep t) hPivot hSlope

private theorem parallel_of_two_along {σ x : k} {a b d : k × k}
    (h : Along σ x a b) (g : Along σ x 0 d) :
    (b-a).1*d.2-(b-a).2*d.1 = 0 := by
  have u := h.equation
  have v := g.equation
  unfold width xcoord at u v
  simp only [Prod.fst_zero,Prod.snd_zero,sub_zero,mul_zero] at v
  change (b.1-a.1)*d.2-(b.2-a.2)*d.1=0
  linear_combination (b.1-σ*b.2-(a.1-σ*a.2))*v - (d.1-σ*d.2)*u

theorem actual_original_prescribed_native_three_ray_roster [CharZero k]
    (p : ι → k × k) (j : ι) (s : R k)
    (a : Fin 2 → actualReesIndex (center p))
    (e : ∀ i, Cut (center p) (a i) s ≃+* NativeSelectedCutRing (p j) i s)
    (hKeep : MvPolynomial.eval (markCoordinate (p j)) s ≠ 0)
    (v : Diagram) (o : Cluster k) (D : Fin 3 → k × k)
    (hNonzero : ∀ r, D r ≠ 0)
    (hDistinct : ∀ r l, r ≠ l → (D r).1*(D l).2-(D r).2*(D l).1 ≠ 0) :
    ∃ c : Cluster k, c.v = v ∧
      ∀ r, originalSelectedNearRayMark p j s a e hKeep (originalClusterRayRoster c r) =
        originalSelectedNearRayMark p j s a e hKeep (D r) := by
  classical
  have h0 : (0 : k × k) ≠ D 0 := (hNonzero 0).symm
  have h1 : (0 : k × k) ≠ D 1 := (hNonzero 1).symm
  have h2 : (0 : k × k) ≠ D 2 := (hNonzero 2).symm
  obtain ⟨σ,ha,hb,hc⟩ := ((take_slope h0).and ((take_slope h1).and (take_slope h2))).exists
  let x := EPI.Quartet.Conic.slope σ 0 (D 0)
  let y := EPI.Quartet.Conic.slope σ 0 (D 1)
  let z := EPI.Quartet.Conic.slope σ 0 (D 2)
  have hA : Along σ x 0 (D 0) := ha
  have hB : Along σ y 0 (D 1) := hb
  have hC : Along σ z 0 (D 2) := hc
  have hArea (r l : Fin 3) (hr : r ≠ l) :
      EPI.PlaneLine.area 0 (D r) (D l) ≠ 0 := by
    simpa [EPI.PlaneLine.area] using hDistinct r l hr
  have hXY := hA.different hB (hArea 0 1 (by decide))
  have hXZ := hA.different hC (hArea 0 2 (by decide))
  have hYZ := hB.different hC (hArea 1 2 (by decide))
  have hParam : ∀ᶠ t : k in cofinite, t ≠ 0 := (Set.finite_singleton 0).compl_mem_cofinite
  obtain ⟨r,hr,hValid⟩ := (hParam.and (admissible hXY hXZ hYZ (one_ne_zero : (1:k) ≠ 0))).exists
  obtain ⟨a₀,b₀,c₀,d₀,hGeneral,hDir,_hSquares⟩ := prescribe v σ (pow_ne_zero 2 hr) hValid
  let c : Cluster k := ⟨v,a₀,b₀,c₀,d₀,hGeneral,o.pace⟩
  have hNativeNonzero (r : Fin 3) : originalClusterRayRoster c r ≠ 0 := by
    intro he
    let l : Fin 3 := if r=0 then 1 else 0
    have hNe : r ≠ l := by
      by_cases h : r=0 <;> simp [l,h]
    have hD₀ := actual_original_cluster_ray_roster_nonparallel c r l hNe
    apply hD₀
    rw [he]
    simp
  have hParallel (r : Fin 3) :
      (originalClusterRayRoster c r).1*(D r).2-(originalClusterRayRoster c r).2*(D r).1=0 := by
    fin_cases r
    · simpa [originalClusterRayRoster,c] using parallel_of_two_along hDir.first hA
    · simpa [originalClusterRayRoster,c] using parallel_of_two_along hDir.second hB
    · have hThird := hDir.third
      by_cases hStar : v.core.star = true
      · rw [ite_eq_left hStar] at hThird
        simpa [originalClusterRayRoster,originalClusterThirdRay,c,hStar] using
          parallel_of_two_along hThird hC
      · rw [ite_eq_right hStar] at hThird
        simpa [originalClusterRayRoster,originalClusterThirdRay,c,hStar] using
          parallel_of_two_along hThird hC
  exact ⟨c,rfl,fun r =>
    actual_original_parallel_near_ray_mark p j s a e hKeep (originalClusterRayRoster c r)
      (D r) (hNativeNonzero r) (hNonzero r) (hParallel r)⟩

end
end BiranII.OriginalPrescribedNativeRayRoster
