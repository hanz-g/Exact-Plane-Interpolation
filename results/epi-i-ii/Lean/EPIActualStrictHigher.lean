import EPIActualOrdinaryFirstCohomology
import BiranIIOriginalFirstPrebaseWeightedHigherVanishing

/-! Any property already achieved on one strict surface can be enriched
on those very charts. This avoids an independent choice of a blow-up
for the higher cohomology and for the evaluation maps. -/
namespace EPI.ActualNormalConnecting
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalSurfaceAffineParameterOpen
open BiranII.OriginalFiniteSurfaceCenterOnOwnChart
open BiranII.OriginalSurfaceAffineLabel BiranII.OriginalFirstCenterRelativeGlued
open BiranII.OriginalFirstPrebaseStrictSurfaceImage
open BiranII.OriginalTauFirstPlaneLabels EPIOneMarkedRees
open EPIPaperI.CriticalProjectiveX0WeightFrame
open EPI.ActualSiteTensorSection AlgebraicGeometry.Scheme.Modules
open EPI.ActualPolynomialPlaneStructure EPI.ActualPolynomialPlaneRationalMarks
open EPI.ActualArbitraryMarkedPlaneOrdinaryHZero
open BiranII.OriginalSurfaceMarkedCoordinateRoster
open BiranII.OriginalFirstPrebaseStrictWeightedSections
open EPI.ActualArbitraryMarkedPlaneBaseHZero EPI.ActualOpenDualFrame EPI.ActualNativeFrameTransport
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u v
attribute [local instance] MvPolynomial.gradedAlgebra

open BiranII.OriginalFirstRelativeProperEtale
open BiranII.OriginalFirstPrebaseStrictWeightedLineOverBase
open BiranII.OriginalFirstPrebaseStrictWeightedHOneComparison
open BiranII.NativeStandardProjectivePlaneIntegral
open TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualPolynomialPlaneOrdinaryHZeroAllSystems

open BiranII.OriginalFirstPrebaseStrictIntegral
open BiranII.OriginalFirstPrebaseStrictWeightedResolutionPushforward
open BiranII.OriginalFirstPrebaseWeightedHigherVanishing

variable {k : Type u} [Field k] {E X : Scheme.{u}}
    {ι : Type v} [Fintype ι]

abbrev weighted (m : ι → (Spec (CommRingCat.of k) ⟶ E)) (Q : E.Modules)
    (n : ι → ℕ) (u : X ⟶ E) : X.Modules :=
  siteTensor ((Scheme.Modules.pullback u).obj Q) (((∏ i, (m i).ker ^ n i).comap u).sheaf)

def Higher (m : ι → (Spec (CommRingCat.of k) ⟶ E)) (u : X ⟶ E) : Prop :=
  IsIntegral X ∧ ∀ (Q : E.Modules), HasNativeCofinalFrames Q → ∀ n : ι → ℕ,
    HasNativeCofinalFrames (weighted m Q n u) ∧
    ∀ d : ℕ, Subsingleton (Cohomology (weighted m Q n u) (d+2)) ↔
      Subsingleton (Cohomology Q (d+2))

theorem OnStrictRees.higher [IsIntegral E] {π : E ⟶ Spec (CommRingCat.of k)}
    {m : ι → (Spec (CommRingCat.of k) ⟶ E)}
    {hbase : ∀ a, m a ≫ π = 𝟙 (Spec (CommRingCat.of k))}
    {P : ∀ {X : Scheme.{u}}, (X ⟶ E) → Prop}
    (g : OnStrictRees π m hbase P) (hE : IsProper π) :
    OnStrictRees π m hbase (fun u => P u ∧ Higher m u) := by
  classical
  obtain ⟨A,alg,v,hv,hOpen,owns,coord,avoid,hEtale,hKer,t⟩ := g
  let _ : ∀ i, Algebra k (A i) := alg
  let _ : ∀ i, IsOpenImmersion (v i) := hOpen
  let I : (CategoryTheory.Limits.pullback π (originalParameterProjection k)).IdealSheafData :=
    ⨅ i, (originalSurfaceZeroRosterMark (π := π) (p := m) (hbase := hbase) i).ker
  let hI : I = ⨅ i, (originalSurfaceZeroRosterMark (π := π) (p := m) (hbase := hbase) i).ker := rfl
  have hProper := actual_original_first_glued_to_parameter_isProper_of_etale
    (π := π) (A := fun i => (A i : Type u)) (v := v) (hv := hv)
    (I := I) (p := m) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) hE coord hEtale
  obtain ⟨hInt,_,_⟩ := actual_original_first_prebase_strict_integral_and_off_mark
    (π := π) (A := fun i => (A i : Type u)) (v := v) (hv := hv)
    (I := I) (p := m) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) hProper coord hKer hEtale
  refine ⟨A,alg,v,hv,hOpen,owns,coord,avoid,hEtale,hKer,t,hInt,fun Q hQ n => ?_⟩
  obtain ⟨_,hM,_⟩ := actual_original_first_prebase_strict_weighted_resolution_pushforward
    (π := π) (A := fun i => (A i : Type u)) (v := v) (hv := hv)
    (I := I) (p := m) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) hProper coord hKer hEtale n Q hQ
  obtain ⟨eL⟩ := actual_original_first_prebase_strict_weighted_line_over_base
    (π := π) (A := fun i => (A i : Type u)) (v := v) (hv := hv)
    (I := I) (p := m) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) hProper coord hKer hEtale Finset.univ n Q
  constructor
  · intro U x hx
    obtain ⟨V,hVU,hxV,⟨b⟩⟩ := hM U x hx
    exact ⟨V,hVU,hxV,⟨b ≪≫ (restrictFunctor V.ι).mapIso eL⟩⟩
  · intro d
    exact (Scheme.Modules.subsingleton_cohomology_congr eL (d+2)).symm.trans
      (actual_original_first_prebase_weighted_higher_zero_iff
        (π := π) (A := fun i => (A i : Type u)) (v := v) (hv := hv)
        (I := I) (p := m) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)
        Q hQ n hProper coord hKer hEtale d)

end
end EPI.ActualNormalConnecting
