import BiranIIOriginalIntrinsicClusterCharts

/-! Rigid data for an actual original intrinsic near-ray chart.
Every field is the literal output already proved for the original
proper labels. The record is inhabited, and its native marking is
defined from these very same charts, independently of alternative
valid representatives. This boundary avoids repeatedly elaborating
the entire chart-existence telescope in native Picard statements. -/
namespace BiranII.OriginalIntrinsicChartData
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

open BiranII.OriginalIntrinsicClusterCharts

structure Data (p : I ⊕ J → k × k) where
  s : J → R k
  a : ∀ _j : J, Fin 2 → actualReesIndex (center p)
  e : ∀ (j : J) (i : Fin 2), Cut (center p) (a j i) (s j) ≃+*
    NativeSelectedCutRing (p (.inr j)) i (s j)
  hKeep : ∀ j, MvPolynomial.eval (markCoordinate (p (.inr j))) (s j) ≠ 0
  hs : ∀ j, s j ≠ 0
  hOther : ∀ (j : J) (b : I ⊕ J), b ≠ .inr j → s j ∈ markedIdeal (p b)
  hGen : ∀ j i, (a j i).val = s j * markedGenerator (p (.inr j)) i
  hCoe : ∀ j i f, e j i (coefficient (center p) (a j i) (s j) f) =
    nativeSelectedCutBaseCoeff (p (.inr j)) i (s j) f
  hRatio : ∀ (j : J) (i : Fin 2), e j i (includeChart (center p) (a j i) (s j)
      (reesChartRatio (center p) (a j i) (a j i.rev))) =
      localizedDirectionCoefficient (p (.inr j)) i (nativeCoeff (p (.inr j)) i (s j))
        (EPI.Incidence.Coble.PlaneBlowup.slope (p (.inr j)) i)
  hIndep : ∀ (j : J) (s' : R k) (a' : Fin 2 → actualReesIndex (center p))
      (e' : ∀ i, Cut (center p) (a' i) s' ≃+* NativeSelectedCutRing (p (.inr j)) i s')
      (_hCoe' : ∀ i f, e' i (coefficient (center p) (a' i) s' f) =
        nativeSelectedCutBaseCoeff (p (.inr j)) i s' f)
      (hKeep' : MvPolynomial.eval (markCoordinate (p (.inr j))) s' ≠ 0)
      (d : k × k),
      originalSelectedNearRayMark p (.inr j) (s j) (a j) (e j) (hKeep j) d =
        originalSelectedNearRayMark p (.inr j) s' a' e' hKeep' d

def Data.mark {p : I ⊕ J → k × k} (C : Data p) (j : J) (d : k × k) :
    Spec (CommRingCat.of k) ⟶ (originalFiniteProjectiveCenter p).blowup :=
  originalSelectedNearRayMark p (.inr j) (C.s j) (C.a j) (C.e j) (C.hKeep j) d

theorem actual_original_intrinsic_chart_data_nonempty (p : I ⊕ J → k × k)
    (hp : Function.Injective p) : Nonempty (Data p) := by
  obtain ⟨s,a,e,hKeep,hs,hOther,hGen,hCoe,hRatio,hIndep⟩ :=
    actual_original_intrinsic_cluster_charts p hp
  exact ⟨⟨s,a,e,hKeep,hs,hOther,hGen,hCoe,hRatio,hIndep⟩⟩

end
end BiranII.OriginalIntrinsicChartData
