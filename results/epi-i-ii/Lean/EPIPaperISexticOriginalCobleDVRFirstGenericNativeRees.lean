import EPIPaperISexticOriginalCobleDVRFirstGenericMarkedCentre
import EPIPaperICobleSecondNativeReesSectionTransition

/-! Base change of the actual original left marked Rees arm. Both scheme
projections and the coefficient are literal, including the original
first-family coefficient morphism on this arm. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits BiranII
open EPIPaperI.CriticalActualRelativeTenMarkCenter (Plane center)
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.algebraMvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev L := OriginalCobleDVRGenericField K
private abbrev P := MvPolynomial (Fin 2) (L K)
private abbrev j := originalCobleDVRGenericMarkedCenter K v
private abbrev J := center (originalCobleDVRMarkedArc K v)
private abbrev m := originalCobleDVRGenericAffineCoefficient K
abbrev OriginalCobleDVRFirstGenericLeftArm := Proj (reesAlgebra.grade (j K v))
abbrev originalCobleDVRFirstGenericLeftToAffine :
    OriginalCobleDVRFirstGenericLeftArm K v ⟶ Spec (CommRingCat.of (P K)) :=
  reesProjToBaseSpec (j K v)

abbrev originalCobleDVRFirstGenericNativeGradedMap :
    reesAlgebra.grade (J K v) →+*ᵍ reesAlgebra.grade (j K v) :=
  nativeReesSectionGradedMap (m K) (originalCobleDVRGenericMarkedCenter_eq K v).le

theorem originalCobleDVRFirstGenericNativeGradedMap_relevant :
    HomogeneousIdeal.irrelevant (reesAlgebra.grade (j K v)) ≤
      (HomogeneousIdeal.irrelevant (reesAlgebra.grade (J K v))).map
        (originalCobleDVRFirstGenericNativeGradedMap K v) :=
  native_section_restriction_relevant (m K) (originalCobleDVRGenericMarkedCenter_eq K v)

abbrev originalCobleDVRFirstGenericNativeLeft :
    OriginalCobleDVRFirstGenericLeftArm K v ⟶ originalCobleDVRNativeLeftArm K v :=
  Proj.map (originalCobleDVRFirstGenericNativeGradedMap K v)
    (originalCobleDVRFirstGenericNativeGradedMap_relevant K v)

theorem originalCobleDVRFirstGenericNativeLeft_cartesian :
    IsPullback (originalCobleDVRFirstGenericNativeLeft K v)
      (originalCobleDVRFirstGenericLeftToAffine K v)
      (originalCobleDVRNativeLeftProjection K v) (Spec.map (CommRingCat.ofHom (m K))) :=
  native_section_restriction_cartesian (m K) (originalCobleDVRGenericMarkedCenter_eq K v)
    (by
      change (algebraMap (Plane K) (P K)).Flat
      exact RingHom.flat_algebraMap_iff.mpr (originalCobleDVRGenericAffineCoefficient_flat K))

theorem originalCobleDVRFirstGenericNativeLeft_coefficient_cartesian :
    IsPullback (originalCobleDVRFirstGenericNativeLeft K v)
      (originalCobleDVRFirstGenericLeftToAffine K v≫
        Spec.map (CommRingCat.ofHom (MvPolynomial.C : L K →+* P K)))
      (originalCobleDVRNativeLeftProjection K v≫
        Spec.map (CommRingCat.ofHom (MvPolynomial.C : PowerSeries K →+* Plane K)))
      (Spec.map (CommRingCat.ofHom (algebraMap (PowerSeries K) (L K)))) :=
  (originalCobleDVRFirstGenericNativeLeft_cartesian K v).paste_vert
    (originalCobleDVRGenericAffineCoefficient_cartesian K)

end EPIPaperISexticProj.E0AlgebraicSpecialization
