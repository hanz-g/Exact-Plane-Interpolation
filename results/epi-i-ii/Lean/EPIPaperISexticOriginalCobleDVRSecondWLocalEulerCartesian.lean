import EPIPaperISexticOriginalCobleDVRSecondWLocalEulerProjection

/-! Separate the categorical transport from elaboration of the
original local W coefficient and chart definitions. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits BiranII
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u

private theorem euler_cartesian_transport {K D : Type u} [CommRing K] [CommRing D] [Algebra K D]
    {X : Scheme.{u}}
    (E : X ≅ standardBinaryProj D) (p : X ⟶ Spec (CommRingCat.of D))
    (hE : E.hom ≫ standardBinaryProjection D=p) (δ : D) :
    IsPullback (E.hom ≫ (standardBinaryEulerChangeIso D δ).hom ≫ standardBinaryScalarProjection K D)
      p (standardBinaryProjection K) (Spec.map (CommRingCat.ofHom (algebraMap K D))) := by
  let H := E ≪≫ standardBinaryEulerChangeIso D δ
  let z := standardBinaryScalarProjection K D
  have hP : H.hom ≫ standardBinaryProjection D = p :=
    (Category.assoc _ _ _).trans
      ((congrArg (fun q => E.hom ≫ q) (standardBinaryEulerChangeIso_over_coefficient D δ)).trans hE)
  have h := standardBinaryScalarProjection_cartesian K D
  have h' : IsPullback (H.hom ≫ z) p (standardBinaryProjection K)
      (Spec.map (CommRingCat.ofHom (algebraMap K D))) :=
    h.of_iso' H (Iso.refl _) (Iso.refl _) (Iso.refl _) (Category.comp_id _).symm
      (hP.trans (Category.comp_id _).symm)
      ((Category.id_comp _).trans (Category.comp_id _).symm)
      ((Category.id_comp _).trans (Category.comp_id _).symm)
  exact (congrArg (fun z' => IsPullback z' p (standardBinaryProjection K)
    (Spec.map (CommRingCat.ofHom (algebraMap K D)))) (Category.assoc _ _ _)).mp h'

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev Y := originalCobleDVRFirstGlued K v
private abbrev I (U : (Y K v).affineOpens) := (originalCobleDVRSecondCenter K v).ideal U
private abbrev D (U : (Y K v).affineOpens) := OriginalCobleDVRSecondCentreAffineRing K v U
private abbrev j := originalCobleDVRSecondCenterAffineChart K v
private abbrev p := originalCobleDVRSecondGlobalWToGamma K v

theorem originalCobleDVRSecondW_localEulerProjection_cartesian
    (U : (Y K v).affineOpens) (t s : actualReesIndex (I K v U))
    (R : OriginalCobleDVRSecondWOrderedBinaryReadback K v U t s) (δ : D K v U) :
    IsPullback (originalCobleDVRSecondW_localEulerProjection K v U t s R δ)
      (pullback.fst (j K v U) (p K v)) (standardBinaryProjection K)
      (originalCobleDVRSecondCentreActualToK K v U) := by
  let A := D K v U
  let _ : Algebra K A := (originalCobleDVRSecondCentreActualKRing K v U).toAlgebra
  exact euler_cartesian_transport R.E (pullback.fst (j K v U) (p K v)) R.over δ

end EPIPaperISexticProj.E0AlgebraicSpecialization
