import EPIPaperISexticOriginalCobleDVRSecondActualEulerSeamTensorUnit
import EPIActualNativeAmbientFrameRestrictionToChosenFrame
import EPIActualNativeFrameCommonRefinement

/-! The chosen inverse of the actual glued D ⊗ O(2,1) trivialization.
On every subopen of every original canonical product cell it sends
the literal unit to the tensor of the two restricted actual native
frames. The inverse orientation and chosen frame are explicit. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Opposite Scheme.Modules
open EPI.ActualSiteTensorSection EPI.ActualOpenDualFrame EPI.ActualOpenModuleFrame
open EPI.SchemeNativeCoverFrameCocycle EPI.ActualNativeLaurentChartReadback
open EPI.ActualNativeAmbientFrameRestrictionToChosenFrame OriginalWNativeHomGeometry
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev z := originalCobleDVRSecondActualEulerProjection K
private abbrev W₀ := W K (v K)
private abbrev I := (originalCobleDVRSecondCentralGammaToW K (v K)).ker
private abbrev M := (I K).sheaf
private abbrev L := originalActualEulerSeamPositiveLine K
private abbrev T := siteTensor (M K) (L K)
private abbrev O : (W₀ K).Modules := SheafOfModules.unit (W₀ K).ringCatSheaf
private abbrev U (p : Cell.{u}) := C K (v K) (z K) p
private abbrev A (p : Cell.{u}) := originalActualEulerSeamCanonicalIdealFrame K p.1.down p.2.down
private abbrev B (p : Cell.{u}) := originalCobleWNamedBidegreeCellFrame K (v K) (z K) (2:ℤ) 1 p.1.down p.2.down
private abbrev F := originalActualEulerSeamTensorFrames K

def originalActualEulerSeamTensorPositiveLineUnitInverse : O K ≅ T K :=
  (originalActualEulerSeamTensorPositiveLineUnitIso K).symm

theorem original_actual_Euler_seam_tensor_unit_inverse_frame
    (p : Cell.{u}) (V : (W₀ K).Opens) (hV : V≤U K p) :
    (originalActualEulerSeamTensorPositiveLineUnitInverse K).hom.app V (1 : Γ(W₀ K,V))=
      (F K).on p V hV := by
  let e := originalActualEulerSeamTensorPositiveLineUnitIso K
  let s := (F K).on p V hV
  have h : e.hom.app V s=(1 : Γ(W₀ K,V)) := by
    simpa only [one_smul] using original_actual_Euler_seam_tensor_unit_frame_value K p V hV (1 : Γ(W₀ K,V))
  have hInv : e.inv.app V (e.hom.app V s)=s :=
    congrArg (fun m : T K ⟶ T K => m.app V s) e.hom_inv_id
  exact (congrArg (e.inv.app V).hom h).symm.trans hInv

set_option maxRecDepth 1600 in
theorem original_actual_Euler_seam_tensor_unit_inverse_restricted_pair_frame
    (p : Cell.{u}) (V : (W₀ K).Opens) (hV : V≤U K p) :
    (originalActualEulerSeamTensorPositiveLineUnitInverse K).hom.app V (1 : Γ(W₀ K,V))=
      ambientCompatibleFrameSection (T K) V (actualNativeOpenTensorPairFrame (M K) (L K) V
        (restrictNativeFrame (M K) (homOfLE hV) (A K p))
        (restrictNativeFrame (L K) (homOfLE hV) (B K p))) := by
  let a := restrictNativeFrame (M K) (homOfLE hV) (A K p)
  let b := restrictNativeFrame (L K) (homOfLE hV) (B K p)
  have ha : (M K).presheaf.map (homOfLE hV).op (ambientCompatibleFrameSection (M K) (U K p) (A K p))=
      (1 : Γ(W₀ K,V)) • ambientCompatibleFrameSection (M K) V a :=
    (actual_over_site_frame_section_restrict (M K) hV (A K p)).symm.trans (one_smul _ _).symm
  have hb : (L K).presheaf.map (homOfLE hV).op (ambientCompatibleFrameSection (L K) (U K p) (B K p))=
      (1 : Γ(W₀ K,V)) • ambientCompatibleFrameSection (L K) V b :=
    (actual_over_site_frame_section_restrict (L K) hV (B K p)).symm.trans (one_smul _ _).symm
  let s : Γ(T K,V) :=
    ambientCompatibleFrameSection (T K) V (actualNativeOpenTensorPairFrame (M K) (L K) V a b)
  have hR : (T K).presheaf.map (homOfLE hV).op
      (ambientCompatibleFrameSection (T K) (U K p)
        (actualNativeOpenTensorPairFrame (M K) (L K) (U K p) (A K p) (B K p))) =
      ((1 : Γ(W₀ K,V)) * 1) • s :=
    actual_native_tensor_frame_ambient_restriction_to_chosen (M K) (L K) hV a (A K p)
      b (B K p) 1 1 ha hb
  have hF : (F K).on p V hV=s := by
    exact hR.trans (by rw [one_mul,one_smul])
  exact (original_actual_Euler_seam_tensor_unit_inverse_frame K p V hV).trans hF

end EPIPaperISexticProj.E0AlgebraicSpecialization
