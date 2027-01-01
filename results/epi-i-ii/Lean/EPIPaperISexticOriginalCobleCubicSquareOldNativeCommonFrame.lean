import EPIPaperISexticOriginalCobleCubicSquareActualOldPulledSection
import EPIActualNativeSignedProjPulledFrameValue

/-! The original F and the square of the same cubic are morphisms into
the same pulled O(6). On each true chart they read in one and the same
frame, with C² read as the square of the actual pulled cubic coefficient. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open Scheme.Modules EPI.ActualNativePullbackSections EPI.ActualSignedProjPulledFrames
open EPI.ActualOpenModuleFrame EPI.ActualOpenDualFrame EPI.ActualNativeLaurentChartReadback EPI.ProjSignedHomogeneousShift
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev Y := OriginalCobleGluedOldArm K
private abbrev π := originalCobleGluedOldProjection K
private abbrev T := originalCobleOldHomogeneousPulledTwist K 6

abbrev originalCobleOldPulledCubicCoefficient (p : planeGrade K 3) (i : Fin 3)
    (V : (Y K).Opens) (hV : V ≤ (π K) ⁻¹ᵁ originalCobleCubicSquarePlaneOpen K i) :
    Γ(Y K,V) :=
  (π K).appLE (originalCobleCubicSquarePlaneOpen K i) V hV
    (originalCoblePlaneHomogeneousChartCoefficient K 3 p i)

abbrev originalCobleOldPulledSexticCoefficient (i : Fin 3)
    (V : (Y K).Opens) (hV : V ≤ (π K) ⁻¹ᵁ originalCobleCubicSquarePlaneOpen K i) :
    Γ(Y K,V) :=
  (π K).appLE (originalCobleCubicSquarePlaneOpen K i) V hV
    (originalCoblePlaneHomogeneousChartCoefficient K 6 (originalCobleSexticDegreeSixNumerator K) i)

theorem original_coble_old_cubic_square_and_sextic_native_same_frame
    (p : planeGrade K 3) (i : Fin 3) (V : (Y K).Opens)
    (hV : V ≤ (π K) ⁻¹ᵁ originalCobleCubicSquarePlaneOpen K i) :
    let v := originalCobleOldHomogeneousPulledChartFrameSection K 6 i V hV
    Function.Bijective (fun r : Γ(Y K,V) => r • v) ∧
    Scheme.Modules.Hom.app (X := Y K) (originalCobleOldSexticPulledArrow K) V (1 : Γ(Y K,V)) =
      originalCobleOldPulledSexticCoefficient K i V hV • v ∧
    Scheme.Modules.Hom.app (X := Y K) (originalCobleOldCubicSquarePulledArrow K p) V (1 : Γ(Y K,V)) =
      (originalCobleOldPulledCubicCoefficient K p i V hV)^2 • v := by
  let U := originalCobleCubicSquarePlaneOpen K i
  let e := actualSignedProjPulledFrame (planeGrade K) (π K) (T K) 6 (Iso.refl _)
    (planeY_grade K i) U le_rfl
  let v := originalCobleOldHomogeneousPulledChartFrameSection K 6 i V hV
  let eV := restrictNativeFrame (T K) (homOfLE hV) e
  have hv : ambientCompatibleFrameSection (T K) V eV = v :=
    actual_signed_Proj_pulled_frame_ambient_section_on_subopen (planeGrade K) (π K)
      6 (planeY_grade K i) U le_rfl V hV
  let z : Γ(T K,V) := ambientCompatibleFrameSection (T K) V eV
  let j : V ⟶ V := homOfLE le_rfl
  have hj : j = 𝟙 V := Subsingleton.elim _ _
  have hz : (T K).presheaf.map j.op z = z := by
    rw [hj,op_id]
    exact ConcreteCategory.congr_hom ((T K).presheaf.map_id (op V)) z
  have hBasis : Function.Bijective (fun r : Γ(Y K,V) => r • v) :=
    (congrArg (fun s : Γ(T K,V) => Function.Bijective (fun r : Γ(Y K,V) => r • s)) (hz.trans hv)).mp
      (ambientCompatibleFrameSection_bijective (T K) V eV V le_rfl)
  have hRead (P : planeGrade K 6) :
      Scheme.Modules.Hom.app (X := Y K)
        ((T K).unitHomEquivTop.symm (originalCobleOldHomogeneousPulledSection K 6 P)) V (1 : Γ(Y K,V)) =
      (π K).appLE U V hV (originalCoblePlaneHomogeneousChartCoefficient K 6 P i) • v :=
    ((T K).unitHomEquivTop_symm_val_app
      (originalCobleOldHomogeneousPulledSection K 6 P) V (1 : Γ(Y K,V))).trans
      ((one_smul _ _).trans (original_coble_actual_old_homogeneous_section_coefficient K 6 P i V hV))
  have hSq :
      (π K).appLE U V hV
          (originalCoblePlaneHomogeneousChartCoefficient K 6 (originalCobleCubicSquarePlaneNumerator K p) i) =
        (originalCobleOldPulledCubicCoefficient K p i V hV)^2 :=
    (congrArg ((π K).appLE U V hV) (original_coble_native_cubic_square_coefficient K p i)).trans
      (map_pow ((π K).appLE U V hV).hom _ 2)
  exact ⟨hBasis,hRead (originalCobleSexticDegreeSixNumerator K),
    (hRead (originalCobleCubicSquarePlaneNumerator K p)).trans (congrArg (fun a : Γ(Y K,V) => a • v) hSq)⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
