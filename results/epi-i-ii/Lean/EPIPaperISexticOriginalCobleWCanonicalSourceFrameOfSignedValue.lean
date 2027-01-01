import EPIPaperISexticOriginalCobleWCanonicalSourceCommonValue
import EPIActualNativeFrameCommonRefinement
/-! Equality with the same canonical source frame follows from exact
signed generator value on this genuine smaller W cell open. The raw
triple pullback formula is obtained by independent strict source reads,
not re-elaborated in this frame-injection declaration. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj OriginalWNativeHomGeometry
open AlgebraicGeometry CategoryTheory Opposite Scheme.Modules
open EPI.ActualOpenModuleFrame EPI.ActualOpenDualFrame EPI.ActualNativeLaurentChartReadback
open EPI.ActualNativePullbackSections
open scoped AlgebraicGeometry
set_option autoImplicit false
set_option maxRecDepth 4096
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
variable (p_z : W K v ⟶ Proj (grade K))
private abbrev p_y := originalCobleDVRSecondWToBinaryGamma K v
private abbrev N (t : ℕ) := -((20*t : ℕ) : ℤ)
private abbrev U (p : Cell.{u}) := Proj.basicOpen (grade K) (MvPolynomial.X p.1.down)
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf
private theorem cellBase (p : Cell.{u}) : C K v p_z p ≤ (p_y K v)⁻¹ᵁ U K p := inf_le_left

theorem original_Coble_W_source_frame_is_canonical_of_signed_value
    (t : ℕ) (p : Cell.{u}) (T : (W K v).Opens) (hT : T≤C K v p_z p)
    (R : O T.toScheme ≅ (A K v t).restrict T.ι)
    (hR : (originalCobleDVRSecondWNativeSourceSignedIso K v t).hom.app T
      (ambientCompatibleFrameSection (A K v t) T R)=
        actualNativePullSectionLE (p_y K v) (Proj.twistingSheaf (grade K) (N t)) (U K p) T
          (hT.trans (cellBase K v p_z p))
          (Proj.twistingSheaf.epiThinChartGenerator (N t) (MvPolynomial.X p.1.down)
            (originalCobleDVRSecondWBinaryLiteralDegreeOne K p.1.down) (U K p) le_rfl)) :
    R=restrictNativeFrame (A K v t) (homOfLE hT) (sourceFrame K v p_z t p) := by
  let M := A K v t
  let L := Proj.twistingSheaf (grade K) (N t)
  let E := originalCobleDVRSecondWNativeSourceSignedIso K v t
  let B := restrictNativeFrame M (homOfLE hT) (sourceFrame K v p_z t p)
  let r := actualNativePullSectionLE (p_y K v) L (U K p) T
    (hT.trans (cellBase K v p_z p))
    (Proj.twistingSheaf.epiThinChartGenerator (N t) (MvPolynomial.X p.1.down)
      (originalCobleDVRSecondWBinaryLiteralDegreeOne K p.1.down) (U K p) le_rfl)
  have hB : ambientCompatibleFrameSection M T B=E.inv.app T r :=
    (actual_over_site_frame_section_restrict M hT (sourceFrame K v p_z t p)).trans
      (original_Coble_W_canonical_source_section_restrict_to_true_common_open K v p_z t p T hT)
  have hB' : E.hom.app T (ambientCompatibleFrameSection M T B)=r :=
    (congrArg (E.hom.app T).hom hB).trans
      (congrArg (fun m : (pullback (p_y K v)).obj L ⟶ (pullback (p_y K v)).obj L => m.app T r) E.inv_hom_id)
  have hS : ambientCompatibleFrameSection M T R=ambientCompatibleFrameSection M T B :=
    (ConcreteCategory.bijective_of_isIso (E.hom.app T)).injective (hR.trans hB'.symm)
  apply Iso.ext
  exact (ambientCompatibleFrameSection_hom M T R).symm.trans
    ((congrArg (frameHom M T) hS).trans (ambientCompatibleFrameSection_hom M T B))
end EPIPaperISexticProj.E0AlgebraicSpecialization
