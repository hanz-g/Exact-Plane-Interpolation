import EPIPaperISexticOriginalCobleDVRSecondCentreAffineRestriction
import EPIPaperISexticOriginalCobleOriginalGammaAExceptionalIdeal

/-! Restrict the specified original Gamma_A affine coefficient
isomorphism to any smaller actual first-family affine. The resulting
ring map from SrcA is over the same canonical Gamma inclusion, and
reads each actual first-family coefficient, not a separately chosen lift. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev Y := originalCobleDVRFirstGlued K v
private abbrev D (U : (Y K v).affineOpens) := OriginalCobleDVRSecondCentreAffineRing K v U
private abbrev j := originalCobleDVRSecondCenterAffineChart K v
private abbrev q (U : (Y K v).affineOpens) := Ideal.Quotient.mk ((originalCobleDVRSecondCenter K v).ideal U)

def originalCobleDVRSecondGammaACommonCoefficient
    {U V : (Y K v).affineOpens} (h : V≤U) (e : D K v U ≃+* SrcA K) :
    SrcA K →+* D K v V :=
  (originalCobleDVRSecondCentreAffineRestriction K v h).comp e.symm.toRingHom

theorem originalCobleDVRSecondGammaACommonCoefficient_over_Gamma
    {U V : (Y K v).affineOpens} (h : V≤U) (e : D K v U ≃+* SrcA K)
    (he : Spec.map (CommRingCat.ofHom e.toRingHom) ≫ j K v U =
      originalCobleGammaConormalAChart K) :
    Spec.map (CommRingCat.ofHom (originalCobleDVRSecondGammaACommonCoefficient K v h e)) ≫
      originalCobleGammaConormalAChart K = j K v V := by
  let a := CommRingCat.ofHom e.toRingHom
  let b := CommRingCat.ofHom e.symm.toRingHom
  let c := CommRingCat.ofHom (originalCobleDVRSecondCentreAffineRestriction K v h)
  have hi : a ≫ b = 𝟙 (CommRingCat.of (D K v U)) := by
    apply CommRingCat.hom_ext
    exact RingHom.ext e.symm_apply_apply
  have hι : Spec.map b ≫ Spec.map a = 𝟙 (Spec (CommRingCat.of (D K v U))) :=
    (Spec.map_comp a b).symm.trans ((congrArg Spec.map hi).trans (Spec.map_id _))
  have hbase : Spec.map b ≫ originalCobleGammaConormalAChart K = j K v U :=
    (congrArg (fun z => Spec.map b ≫ z) he.symm).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (fun z => z ≫ j K v U) hι).trans (Category.id_comp _)))
  change Spec.map (b ≫ c) ≫ originalCobleGammaConormalAChart K = _
  calc
    _ = (Spec.map c ≫ Spec.map b) ≫ originalCobleGammaConormalAChart K :=
      congrArg (fun z => z ≫ originalCobleGammaConormalAChart K) (Spec.map_comp b c)
    _ = Spec.map c ≫ (Spec.map b ≫ originalCobleGammaConormalAChart K) := Category.assoc _ _ _
    _ = Spec.map c ≫ j K v U := congrArg (fun z => Spec.map c ≫ z) hbase
    _ = _ := originalCobleDVRSecondCentreAffineRestriction_over_Gamma K v h

theorem originalCobleDVRSecondGammaACommonCoefficient_of_actual_section
    {U V : (Y K v).affineOpens} (h : V≤U) (e : D K v U ≃+* SrcA K)
    (a : Γ(Y K v,U.val)) (z : SrcA K) (hz : e (q K v U a)=z) :
    q K v V ((originalCobleDVRSecondAffineRestriction K v h) a) =
      originalCobleDVRSecondGammaACommonCoefficient K v h e z := by
  let κ := originalCobleDVRSecondCentreAffineRestriction K v h
  have ha : q K v U a = e.symm z := (e.symm_apply_apply _).symm.trans (congrArg e.symm hz)
  exact (originalCobleDVRSecondCentreAffineRestriction_on_coeff K v h a).symm.trans (congrArg κ ha)

end EPIPaperISexticProj.E0AlgebraicSpecialization
