import EPIPaperISexticOriginalCobleOldDoubleProductSexticIso
import EPIPaperISexticOriginalCobleOldPhysicalPlaneCanonicalFrame
import EPIActualNativeSmallerOpenPullbackFrameEquality

/-! The exact integer degree cast in the original old extending
target commutes with its double inclusion and preserves the
particular physical plane-coordinate frame. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Opposite Scheme.Modules
open EPI.ActualOpenModuleFrame EPI.ActualPullbackOpenFrame EPI.ActualNativePulledFrameUnit
open EPI.ActualNativeRegularProductPullback EPI.ActualNativeDoubleProductImage
open EPI.ActualOpenDualFrame EPI.ActualSmallerOpenPullbackFrame EPI.ProjSignedHomogeneousShift
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev S := OriginalCobleGluedOldArm K
private abbrev p := originalCobleGluedOldProjection K
private abbrev J := originalCobleOldExceptionalIdeal K
private abbrev D := originalCobleStrictTransformIdeal K
private abbrev M (n : ℤ) := originalCobleOldNativePulledTwistInt K n
private abbrev B (q : ℕ) (n : ℤ) := product ((D K)^q) (product ((J K)^(2*q)) (M K n))
private abbrev F (i : Fin 3) := originalCobleSexticPowerFrameOpen K i
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

def originalCobleOldActualDoubleProductDegreeCast (q : ℕ) (n n' : ℤ) (h : n=n') :
    B K q n ≅ B K q n' := eqToIso (congrArg (B K q) h)

theorem original_coble_old_double_product_degree_cast_insertion
    (q : ℕ) (n n' : ℤ) (h : n=n') :
    (originalCobleOldActualDoubleProductDegreeCast K q n n' h).hom≫
      doubleProductι ((J K)^(2*q)) ((D K)^q) (M K n') =
      doubleProductι ((J K)^(2*q)) ((D K)^q) (M K n)≫(eqToIso (congrArg (M K) h)).hom := by
  subst n'
  change 𝟙 _≫doubleProductι ((J K)^(2*q)) ((D K)^q) (M K n)=
    doubleProductι ((J K)^(2*q)) ((D K)^q) (M K n)≫𝟙 _
  exact (Category.id_comp _).trans (Category.comp_id _).symm

def originalCobleOldIntegerPlanePhysicalFrame (n : ℤ) (i : Fin 3) (V : (S K).Opens)
    (hV : V≤p K ⁻¹ᵁ F K i) :
    O V.toScheme ≅ (M K n).restrict V.ι :=
  actualSmallerOpenPullbackFrame (p K) (F K i) V hV (Proj.twistingSheaf (planeGrade K) n)
    (originalCobleSexticPowerTwistFrame K n i)

theorem original_coble_old_integer_plane_frame_degree_cast
    (n n' : ℤ) (h : n=n') (i : Fin 3) (V : (S K).Opens)
    (hV : V≤p K ⁻¹ᵁ F K i) :
    (eqToIso (congrArg (M K) h)).hom.app V
      (ambientCompatibleFrameSection (M K n) V (originalCobleOldIntegerPlanePhysicalFrame K n i V hV)) =
      ambientCompatibleFrameSection (M K n') V (originalCobleOldIntegerPlanePhysicalFrame K n' i V hV) := by
  subst n'
  rfl

theorem original_coble_old_physical_plane_frame_is_integer_frame
    (d : ℕ) (i : Fin 3) (V : (S K).Opens)
    (hV : V≤p K ⁻¹ᵁ F K i) :
    originalCobleActualOldPhysicalPlaneFrame K V i hV d =
      originalCobleOldIntegerPlanePhysicalFrame K (d : ℤ) i V hV := by
  let f : MvPolynomial (Fin 3) K := MvPolynomial.X i
  let hf : f∈planeGrade K 1 := (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X _ i)
  let a := signedNativeChartFrame (planeGrade K) hf (F K i) le_rfl (d : ℤ)
  let b := originalCobleSexticPowerTwistFrame K (d : ℤ) i
  have he : a=b := by
    apply Iso.ext
    exact signedNativeChartFrame_hom (planeGrade K) hf (F K i) le_rfl (d : ℤ)
  have h := actual_smaller_open_pullback_frame_eq_restricted_native (p K) (F K i) V hV
    (Proj.twistingSheaf (planeGrade K) (d : ℤ)) b
  change restrictNativeFrame (M K (d : ℤ)) (homOfLE hV)
    (pullbackOpenFrame (p K) (F K i) (Proj.twistingSheaf (planeGrade K) (d : ℤ)) a)=_
  exact (congrArg (fun e => restrictNativeFrame (M K (d : ℤ)) (homOfLE hV)
    (pullbackOpenFrame (p K) (F K i) (Proj.twistingSheaf (planeGrade K) (d : ℤ)) e)) he).trans h.symm

end EPIPaperISexticProj.E0AlgebraicSpecialization
