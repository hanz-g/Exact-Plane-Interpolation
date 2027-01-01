import EPIPaperISexticOriginalCobleDVRSecondEiWeightedNativeCoefficientFrame
import EPIActualNativePulledIdealPowerFrameRestriction
import EPIActualNativeAmbientFrameRestrictionToChosenFrame

/-! Expand only the true native Hom frame of the actual weighted
coefficient module. This isolates dependent definitional transport
from the already elaborated scalar transition proof. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Scheme.Modules
open EPI.ActualOpenModuleFrame EPI.ActualSiteTensorSection EPI.ActualOpenDualFrame EPI.ActualPullbackOpenFrame
open EPI.ActualRegularPrincipalClosedAffine EPI.ActualNativePulledIdealPowerFrameOverlap
open EPI.ActualNativeAmbientFrameRestrictionToChosenFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev Y := OriginalCobleDVRSecondGlobalRees K v
private abbrev E (i : Fin 10) := OriginalCobleGluedOldUnderlyingExceptionalFibre K (originalCobleFinTenOrder i)
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf
private abbrev A (t : ℕ) := originalCobleDVRSecondExtendingSource K v t
private abbrev B (d q : ℕ) := originalCobleDVRSecondExtendingTarget K v d q
private abbrev J := originalCobleDVRSecondPulledFirstExceptionalIdeal K v
private abbrev V := originalCobleDVRSecondActualOldAmbientIdeal K v
private abbrev C (i : Fin 10) := OriginalCobleActualEiWeightedChart K v i
private abbrev f (i : Fin 10) := originalCobleActualEiToSecond K v i
private abbrev W (i : Fin 10) (r : C K v i) := f K v i ⁻¹ᵁ r.A.val


def originalCobleActualEiExpandedWeightedNativeHomFrame
    (i : Fin 10) (d q t l k : ℕ) (r : C K v i)
    (a : O r.A.val.toScheme ≅ (A K v t).restrict r.A.val.ι)
    (b : O r.A.val.toScheme ≅ (B K v d q).restrict r.A.val.ι) :
    Γ(nativeLinearHomModuleSheaf (originalCobleExtendingWeightedNativeSourceOnEi K v i t)
      (originalCobleExtendingWeightedNativeTargetOnEi K v i d q l k),W K v i r) :=
  nativeLinearHomFrameSection _ _ (W K v i r)
    (pullbackOpenFrame (f K v i) r.A.val (A K v t) a)
    (by
      let g := f K v i
      let M := (Scheme.Modules.pullback g).obj (B K v d q)
      let R := (Scheme.Modules.pullback g).obj ((J K v)^(l-2*k)).sheaf
      let N := (Scheme.Modules.pullback g).obj ((V K v)^k).sheaf
      let eb := pullbackOpenFrame g r.A.val (B K v d q) b
      let er := pullbackOpenFrame g r.A.val ((J K v)^(l-2*k)).sheaf
        (originalCobleActualEiRadiusPowerFrame K v i r (l-2*k))
      let en := pullbackOpenFrame g r.A.val ((V K v)^k).sheaf
        (originalCobleActualEiOldPowerFrame K v i r k)
      exact actualNativeOpenTensorPairFrame (siteTensor M R) N (W K v i r)
        (actualNativeOpenTensorPairFrame M R (W K v i r) eb er) en)

set_option maxRecDepth 2048 in
theorem original_coble_actual_Ei_weighted_Hom_frame_eq_expanded
    (i : Fin 10) (d q t l k : ℕ) (r : C K v i)
    (a : O r.A.val.toScheme ≅ (A K v t).restrict r.A.val.ι)
    (b : O r.A.val.toScheme ≅ (B K v d q).restrict r.A.val.ι) :
    originalCobleActualEiWeightedNativeHomFrame K v i d q t l k r a b =
      originalCobleActualEiExpandedWeightedNativeHomFrame K v i d q t l k r a b := by
  unfold originalCobleActualEiWeightedNativeHomFrame originalCobleActualEiExpandedWeightedNativeHomFrame
  unfold originalCobleActualEiWeightedNativeSourceFrame originalCobleActualEiWeightedNativeTargetFrame
  rfl

end EPIPaperISexticProj.E0AlgebraicSpecialization
