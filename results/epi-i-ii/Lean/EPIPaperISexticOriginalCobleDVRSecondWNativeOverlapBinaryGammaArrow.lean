import EPIPaperISexticOriginalCobleDVRSecondWNativeOverlapCartesian
import EPIPaperISexticOriginalCobleDVRSecondWBinaryHorizontalModules
import EPIPaperISexticOriginalCobleDVRSecondAxisNativeCoefficients

/-! The actual native overlap of W projects to the original binary
Gamma through the precise native base coefficient map. This is the
actual physical morphism, not a model of an overlap. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory BiranII
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev Y := originalCobleDVRFirstGlued K v
private abbrev I (U : (Y K v).affineOpens) := (originalCobleDVRSecondCenter K v).ideal U
private abbrev Q (U : (Y K v).affineOpens) (t s : actualReesIndex (I K v U)) :=
  reesOverlap (I K v U) t s ⧸ nativeExceptionalOverlapIdeal (I K v U) t s
private abbrev D (U : (Y K v).affineOpens) := OriginalCobleDVRSecondCentreAffineRing K v U

abbrev originalCobleWNativeOverlapBaseCoefficient
    (U : (Y K v).affineOpens) (t s : actualReesIndex (I K v U)) :
    D K v U →+* Q K v U t s :=
  (nativeExceptionalOverlapLeft (I K v U) t s).comp (nativeExceptionalChartBase (I K v U) t)

theorem original_Coble_W_native_overlap_projects_to_actual_binary_Gamma
    (U : (Y K v).affineOpens) (t s : actualReesIndex (I K v U)) :
    originalCobleDVRSecondWNativeOverlapToW K v U t s ≫ originalCobleDVRSecondWToBinaryGamma K v =
      Spec.map (CommRingCat.ofHom (originalCobleWNativeOverlapBaseCoefficient K v U t s)) ≫
        originalCobleDVRSecondAxisNativeToBinary K v U := by
  let J := I K v U
  let a := nativeExceptionalFibreChart J t
  let φ := nativeExceptionalOverlapLeft J t s
  let β := nativeExceptionalChartBase J t
  let n := originalCobleDVRSecondNativeExceptionalToGlobalW K v U
  let G := originalCobleDVRSecondGlobalWToGamma K v
  let E := (originalCobleStrictTransformIsoSource K).hom
  let b := originalCobleDVRSecondExceptionalOverGamma K v U
  let j := originalCobleDVRSecondCenterAffineChart K v U
  let f := originalCobleDVRSecondWToBinaryGamma K v
  have hn : n ≫ f = b ≫ E :=
    (Category.assoc n G E).symm.trans
      (congrArg (fun q => q ≫ E) (originalCobleDVRSecondNativeExceptionalToGlobalW_over_Gamma K v U))
  have ha : a ≫ n ≫ f = Spec.map (CommRingCat.ofHom β) ≫ originalCobleDVRSecondAxisNativeToBinary K v U :=
    (congrArg (fun q => a ≫ q) hn).trans ((Category.assoc a b E).symm.trans
      ((congrArg (fun q => q ≫ E) (originalCobleDVRSecondExceptionalOverGamma_on_chart K v U t)).trans
        (Category.assoc (Spec.map (CommRingCat.ofHom β)) j E)))
  have hcomp : Spec.map (CommRingCat.ofHom φ) ≫ Spec.map (CommRingCat.ofHom β) =
      Spec.map (CommRingCat.ofHom (φ.comp β)) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  change ((Spec.map (CommRingCat.ofHom φ) ≫ a) ≫ n) ≫ f =
    Spec.map (CommRingCat.ofHom (φ.comp β)) ≫ originalCobleDVRSecondAxisNativeToBinary K v U
  calc
    _ = Spec.map (CommRingCat.ofHom φ) ≫ a ≫ n ≫ f := by simp only [Category.assoc]
    _ = Spec.map (CommRingCat.ofHom φ) ≫ Spec.map (CommRingCat.ofHom β) ≫
        originalCobleDVRSecondAxisNativeToBinary K v U :=
      congrArg (fun q => Spec.map (CommRingCat.ofHom φ) ≫ q) ha
    _ = _ := (Category.assoc _ _ _).symm.trans (congrArg (fun q => q ≫ originalCobleDVRSecondAxisNativeToBinary K v U) hcomp)

end EPIPaperISexticProj.E0AlgebraicSpecialization
