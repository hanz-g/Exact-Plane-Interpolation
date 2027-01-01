import EPIPaperISexticOriginalCobleOldEiActualWeightedCoefficientModules
import EPIPaperISexticOriginalCobleWholeOldExceptionalExactGammaPairScalar

/-! At equality ℓ=t the own ideal exponent is exactly zero, and the
actual native coefficient line is trivialized by the one chosen
cubic frame and the indicated actual foreign and plane sections.
The same global native scalar is read at the two true branch
contacts of that marked old exceptional fibre. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open EPIPaperISexticProj Scheme.Modules
open EPI.ActualNativeRegularIdealPullback EPI.ActualNativePulledIdealUnitAlongImage
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev Y := OriginalCobleGluedOldArm K
private abbrev E (i : Fin 10) := OriginalCobleGluedOldUnderlyingExceptionalFibre K (originalCobleFinTenOrder i)
private abbrev p (i : Fin 10) := Limits.pullback.fst (originalCobleGluedOldProjection K)
  (originalCobleGluedOldMarkedPlaneFieldPoint K (originalCobleFinTenOrder i))
private abbrev Z (i : Fin 10) := originalCobleOldGammaExceptionalUnion K i
private abbrev j (i : Fin 10) := originalCobleOldGammaExceptionalUnionInclusion K i
private abbrev D (i : Fin 10) := originalCobleOldGammaTwiceExceptionalIdeal K i
private abbrev I (i : Fin 10) := originalCobleOldIndividualExceptionalIdeal K i
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf
private abbrev A (i : Fin 10) : (E K i).Modules :=
  (Scheme.Modules.pullback (p K i)).obj ((I K i)^0).sheaf
private abbrev U := (originalCobleGluedOldProjection K) ⁻¹ᵁ Proj.basicOpen (planeGrade K) (planeY K 0)

def originalCobleOldEiOwnZeroPowerCanonicalUnit (i : Fin 10) : A K i ≅ O (E K i) := by
  let u := nativePulledIncludedIdeal (p K i) ((I K i)^0)
  have hu : IsIso u := by
    apply actual_native_pulled_ideal_inclusion_isIso_of_unit_affine_at_image
    intro x
    obtain ⟨V,hVa,hV,_⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top ((p K i) x))
    refine ⟨⟨V,hVa⟩,hV,?_⟩
    rw [pow_zero]
    rfl
  let _ : IsIso u := hu
  exact asIso u

def originalCobleOldEiWeightEqualityCanonicalFrame
    (i : Fin 10) (t k : ℕ)
    (eZ : O (Z K i) ≅ (Scheme.Modules.pullback (j K i)).obj (D K i).sheaf) :
    O (E K i) ≅ originalCobleOldEiActualWeightedSource K i 0 t k :=
  (originalCobleOldEiActualWeightedSourceRemoveTrivialFactors K i 0 t k eZ ≪≫
    originalCobleOldEiOwnZeroPowerCanonicalUnit K i).symm

theorem original_coble_actual_weight_t_same_scalar_in_the_two_actual_contacts
    (i : Fin 10) (t k : ℕ) (n : ℤ)
    (eZ : O (Z K i) ≅ (Scheme.Modules.pullback (j K i)).obj (D K i).sheaf)
    (a : E K i ⟶ (U K).toScheme) (ha : a ≫ (U K).ι = p K i)
    (m : originalCobleOldEiActualWeightedSource K i 0 t k ⟶
      originalCobleOldEiActualWeightedTarget K i n) :
    let eA := originalCobleOldEiWeightEqualityCanonicalFrame K i t k eZ
    let eB := originalCobleWholeOldEiPlaneFrameFromActualOpen K i n a ha
    let c : Γ(E K i,⊤) := (O (E K i)).unitHomEquivTop (eA.hom ≫ m ≫ eB.inv)
    (originalOldFibreSpecCoefficient (originalWholeOldExceptionalGammaPairPoint K i false)).hom c =
      (originalOldFibreSpecCoefficient (originalWholeOldExceptionalGammaPairPoint K i true)).hom c :=
  original_whole_old_Ei_regular_function_same_scalar_on_actual_Gamma_pair K i
    ((O (E K i)).unitHomEquivTop ((originalCobleOldEiWeightEqualityCanonicalFrame K i t k eZ).hom ≫
      m ≫ (originalCobleWholeOldEiPlaneFrameFromActualOpen K i n a ha).inv))

end EPIPaperISexticProj.E0AlgebraicSpecialization
