import BiranIIOriginalMovingDirectionFiniteMarkedChart
import BiranIIOriginalSelectedDirectionMarkChartIndependent

/-! Choose the actual two native charts at every prescribed original
proper centre, and certify that the resulting near-ray marking is
independent of all valid chart representatives. Isolating this
actual geometry from the large retained Picard test telescope avoids
elaborating the same chart choices again when transporting nef tests. -/
namespace BiranII.OriginalIntrinsicClusterCharts
open AlgebraicGeometry CategoryTheory
open EPIOneMarkedRees EPIOneMarkedRees.Overlap.Fractions
open BiranII EPI.MarkedCenter EPI.CobleReesSeparatorCut
open EPI.Incidence.Coble.PlaneBlowup
open BiranII.NativeOriginalFirstDirectionMark
open BiranII.NativeOriginalMovingDirectionPrincipalChart
open BiranII.NativeOriginalMovingDirectionPrincipalRoster
open BiranII.NativeOriginalMovingDirectionWeightedPrincipalFrame
open BiranII.OriginalMovingDirectionProjectivePlaneFirstChart
open BiranII.OriginalMovingDirectionGlobalSelectedPivot
open BiranII.OriginalMovingDirectionDistinctNearRoster
open BiranII.OriginalMovingDirectionFiniteMarkedChart
open BiranII.OriginalSelectedDirectionMarkChartIndependent
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u w z
variable {k : Type u} [Field k] {I : Type w} [Fintype I] {J : Type z} [Fintype J]
attribute [local instance] MvPolynomial.gradedAlgebra

theorem actual_original_intrinsic_cluster_charts
    (p : I ⊕ J → k × k) (hp : Function.Injective p) :
    ∃ (s : J → R k)
      (a : ∀ _j : J, Fin 2 → actualReesIndex (center p))
      (e : ∀ (j : J) (i : Fin 2), Cut (center p) (a j i) (s j) ≃+*
        NativeSelectedCutRing (p (.inr j)) i (s j)),
      ∃ hKeep : ∀ j, MvPolynomial.eval (markCoordinate (p (.inr j))) (s j) ≠ 0,
        (∀ j, s j ≠ 0) ∧
        (∀ (j : J) (b : I ⊕ J), b ≠ .inr j → s j ∈ markedIdeal (p b)) ∧
        (∀ j i, (a j i).val = s j * markedGenerator (p (.inr j)) i) ∧
        (∀ j i f, e j i (coefficient (center p) (a j i) (s j) f) =
          nativeSelectedCutBaseCoeff (p (.inr j)) i (s j) f) ∧
        (∀ (j : J) (i : Fin 2), e j i (includeChart (center p) (a j i) (s j)
          (reesChartRatio (center p) (a j i) (a j i.rev))) =
          localizedDirectionCoefficient (p (.inr j)) i (nativeCoeff (p (.inr j)) i (s j))
            (EPI.Incidence.Coble.PlaneBlowup.slope (p (.inr j)) i)) ∧
        (∀ (j : J) (s' : R k) (a' : Fin 2 → actualReesIndex (center p))
          (e' : ∀ i, Cut (center p) (a' i) s' ≃+*
            NativeSelectedCutRing (p (.inr j)) i s')
          (_hCoe' : ∀ i f, e' i (coefficient (center p) (a' i) s' f) =
            nativeSelectedCutBaseCoeff (p (.inr j)) i s' f)
          (hKeep' : MvPolynomial.eval (markCoordinate (p (.inr j))) s' ≠ 0)
          (d : k × k),
          originalSelectedNearRayMark p (.inr j) (s j) (a j) (e j) (hKeep j) d =
            originalSelectedNearRayMark p (.inr j) s' a' e' hKeep' d) := by
  classical
  have hChart (j : J) :
      ∃ (s : R k) (a : Fin 2 → actualReesIndex (center p))
        (e : ∀ i, Cut (center p) (a i) s ≃+* NativeSelectedCutRing (p (.inr j)) i s),
        s ≠ 0 ∧ MvPolynomial.eval (markCoordinate (p (.inr j))) s ≠ 0 ∧
        (∀ b : I ⊕ J, b ≠ .inr j → s ∈ markedIdeal (p b)) ∧
        (∀ i, (a i).val = s * markedGenerator (p (.inr j)) i) ∧
        (∀ i f, e i (coefficient (center p) (a i) s f) =
          nativeSelectedCutBaseCoeff (p (.inr j)) i s f) ∧
        (∀ i, e i (includeChart (center p) (a i) s
          (reesChartRatio (center p) (a i) (a i.rev))) =
          localizedDirectionCoefficient (p (.inr j)) i (nativeCoeff (p (.inr j)) i s)
            (EPI.Incidence.Coble.PlaneBlowup.slope (p (.inr j)) i)) := by
    obtain ⟨s,hs,hKeep,hOther,a,e,hGen,hCoe,hRatio⟩ :=
      actual_original_finite_ordered_marked_separator_charts_with_other_ideals p hp (.inr j)
    exact ⟨s,a,e,hs,hKeep,hOther,hGen,hCoe,hRatio⟩
  choose s a e h using hChart
  have hs (j : J) : s j ≠ 0 := (h j).1
  have hKeep (j : J) : MvPolynomial.eval (markCoordinate (p (.inr j))) (s j) ≠ 0 :=
    (h j).2.1
  have hOther (j : J) (b : I ⊕ J) (hb : b ≠ .inr j) :
      s j ∈ markedIdeal (p b) := (h j).2.2.1 b hb
  have hGen (j : J) (i : Fin 2) :
      (a j i).val = s j * markedGenerator (p (.inr j)) i := (h j).2.2.2.1 i
  have hCoe (j : J) (i : Fin 2) (f : R k) :
      e j i (coefficient (center p) (a j i) (s j) f) =
        nativeSelectedCutBaseCoeff (p (.inr j)) i (s j) f := (h j).2.2.2.2.1 i f
  have hRatio (j : J) (i : Fin 2) :
      e j i (includeChart (center p) (a j i) (s j)
        (reesChartRatio (center p) (a j i) (a j i.rev))) =
      localizedDirectionCoefficient (p (.inr j)) i (nativeCoeff (p (.inr j)) i (s j))
        (EPI.Incidence.Coble.PlaneBlowup.slope (p (.inr j)) i) := (h j).2.2.2.2.2 i
  refine ⟨s,a,e,hKeep,hs,hOther,hGen,hCoe,hRatio,?_⟩
  intro j s' a' e' hCoe' hKeep' d
  exact actual_original_selected_near_ray_mark_chart_independent p hp (.inr j)
    (s j) s' (a j) a' (e j) e' (hCoe j) hCoe' (hKeep j) hKeep' d

end
end BiranII.OriginalIntrinsicClusterCharts
