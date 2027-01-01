import EPIPaperISexticOriginalCobleDVRGenericMarkedLocalIdealReadback
import EPIPaperISexticOriginalCobleDVRGenericMarkedLocalCover
import BiranIINativeSelectedWeightedIdealDirectImage

/-! The actual original first generic blowup of all ten marked points:
its weighted exceptional ideal direct image is the original plane
marked centre power, with the exact canonical inclusion. This uses
the actual separator Rees charts and original off-centre identity,
not a blowup over substituted marks. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme.Modules Scheme.IdealSheafData
open BiranII.NativeSelectedWeightedIdealDirectImage BiranII.NativeIdealDirectImage
open scoped AlgebraicGeometry nonZeroDivisors
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev X := OriginalCobleDVRFirstGenericBlowup K v
private abbrev P := OriginalCobleDVRGenericPlane K
private abbrev g := originalCobleDVRFirstGenericBlowupToPlane K v
private abbrev H (m : ℕ) := (originalCobleDVRFirstGenericExceptionalIdeal K v)^m
private abbrev D (m : ℕ) := (originalCobleDVRGenericProjectiveCenter K v)^m
private abbrev W := originalCobleDVRFirstGenericCentreComplement K v
private abbrev off := originalCobleDVRFirstGenericBlowupRight K v
private abbrev A (i : Fin 10) := originalCobleDVRGenericMarkedLocalRingCategory K v i
private abbrev J (i : Fin 10) := originalCobleDVRGenericMarkedLocalCentre K v i
private abbrev x (i : Fin 10) := originalCobleDVRGenericMarkedLocalAxis K v i
private abbrev b (i : Fin 10) := originalCobleDVRGenericMarkedLocalBaseArrow K v i
private abbrev l (i : Fin 10) := originalCobleDVRGenericMarkedLocalReesArrow K v i

theorem original_Coble_actual_first_generic_marked_ideal_direct_image (m : ℕ) :
    IsProper (g K v) ∧ IsIso (nativeStructureDirectImage (g K v)) ∧
      (H K v m).map (g K v) = D K v m ∧
      ∃ e : (pushforward (g K v)).obj (H K v m).sheaf ≅ (D K v m).sheaf,
        e.hom ≫ (D K v m).sheafι ≫ nativeStructureDirectImage (g K v) =
          (pushforward (g K v)).map (H K v m).sheafι := by
  let _ : ∀ i : Fin 10, IsOpenImmersion (b K v i) :=
    originalCobleDVRGenericMarkedLocalBaseArrow_isOpenImmersion K v
  let _ : ∀ i : Fin 10, IsOpenImmersion (l K v i) :=
    originalCobleDVRGenericMarkedLocalReesArrow_isOpenImmersion K v
  exact actual_native_selected_weighted_ideal_direct_image (g K v) (H K v m) (D K v m)
    (W K v) (off K v) (originalCobleDVRFirstGenericBlowup_right_cartesian K v)
    (originalCobleDVRGenericReesOffCentreIdeal K v m) (originalCobleDVRGenericBaseOffCentreIdeal K v m)
    (A K v) (J K v) (x K v) (originalCobleDVRGenericMarkedLocalAxis_mem K v)
    (originalCobleDVRGenericMarkedLocalCentre_span K v) (originalCobleDVRGenericMarkedLocalCentre_pair K v)
    (fun i => originalCobleDVRGenericMarkedLocalAxis_regular K v i 0)
    (fun i => originalCobleDVRGenericMarkedLocalAxis_regular K v i 1)
    (originalCobleDVRGenericMarkedLocal_second_regular_mod_first K v)
    (b K v) (l K v) (originalCobleDVRGenericMarkedLocalRees_cartesian K v)
    (originalCobleDVRGenericMarkedLocalBaseCover K v) (fun _ => m)
    (fun i => originalCobleDVRGenericMarkedLocalReesIdeal_pow K v i m)
    (fun i => originalCobleDVRGenericMarkedLocalBaseIdeal_pow K v i m)

end EPIPaperISexticProj.E0AlgebraicSpecialization
