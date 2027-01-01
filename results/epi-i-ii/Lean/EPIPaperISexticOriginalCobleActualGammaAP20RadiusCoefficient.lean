import EPIPaperISexticOriginalCobleDVRActualGammaAFrameCoeffScalar
import EPIPaperISexticOriginalCobleDVRActualGammaAFrameCommonDefsTau
import EPIPaperISexticOriginalCobleDVRSecondGammaACommonPolynomialRead

/-! The actual chosen physical radius, reduced on the true centre,
is exactly the normalized binary P20/Z^20 scalar, not just its
principal ideal or a unit multiple. The same actual section-map
composition is used over the original Γ_A chart. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Opposite
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev D := OriginalCobleDVRActualGammaAEulerFrameData K
private abbrev U (A : D K) := originalCobleDVRActualGammaAFrameUnitOpen K A
private abbrev C (A : D K) := OriginalCobleDVRSecondCentreAffineRing K (v K) (U K A)
private abbrev B (A : D K) := CommRingCat.of (C K A)
private abbrev j (A : D K) := originalCobleDVRSecondCenterAffineChart K (v K) (U K A)
private abbrev g (A : D K) := j K A ≫ (originalCobleStrictTransformIsoSource K).hom
private abbrev Z := Proj.basicOpen (grade K) (coordZ K)
private abbrev P := Proj.awayToSection (grade K) (coordZ K) (originalCobleGammaP20_Z_degreeZero K)
private abbrev u (A : D K) := originalCobleDVRActualGammaAFrameUnitSection K A
  (originalCobleDVRActualGammaAFrameNativeRadius K)
private abbrev q (A : D K) := Ideal.Quotient.mk ((originalCobleDVRSecondCenter K (v K)).ideal (U K A))

theorem original_Coble_actual_GammaA_P20_radius_coefficient
    (A : D K) (e : C K A ≃+* SrcA K)
    (he : Spec.map (CommRingCat.ofHom e.toRingHom) ≫ j K A = originalCobleGammaConormalAChart K)
    (hZ : ⊤ ≤ (g K A) ⁻¹ᵁ Z K) :
    (Scheme.ΓSpecIso (B K A)).hom ((g K A).appLE (Z K) ⊤ hZ (P K)) =
      q K A (u K A) := by
  let E : CommRingCat.of (C K A) ≅ CommRingCat.of (SrcA K) :=
    { hom := CommRingCat.ofHom e.toRingHom
      inv := CommRingCat.ofHom e.symm.toRingHom
      hom_inv_id := by
        apply CommRingCat.hom_ext
        apply RingHom.ext
        intro x
        exact e.symm_apply_apply x
      inv_hom_id := by
        apply CommRingCat.hom_ext
        apply RingHom.ext
        intro x
        exact e.apply_symm_apply x }
  let r : SrcA K →+* C K A := e.symm.toRingHom
  have hE : Spec.map E.inv ≫ Spec.map E.hom = 𝟙 (Spec (B K A)) :=
    (Spec.map_comp E.hom E.inv).symm.trans ((congrArg Spec.map E.hom_inv_id).trans (Spec.map_id _))
  have hr : Spec.map (CommRingCat.ofHom r) ≫ originalCobleGammaConormalAChart K = j K A :=
    (congrArg (fun z => Spec.map E.inv ≫ z) he.symm).trans
      ((Category.assoc (Spec.map E.inv) (Spec.map E.hom) (j K A)).symm.trans
        ((congrArg (fun z => z ≫ j K A) hE).trans (Category.id_comp _)))
  have hRead := originalCobleDVRSecondAxisNativeChartRead_from_actual_GammaA K (v K) (U K A)
    r hr (Z K) hZ le_rfl (originalCobleGammaP20_Z_degreeZero K)
  let p := P K
  let ι : Z K ⟶ Z K := homOfLE le_rfl
  have hid : ι = 𝟙 (Z K) := Subsingleton.elim _ _
  have hI : (Proj (grade K)).presheaf.map ι.op p = p := by
    rw [hid,op_id]
    exact ConcreteCategory.congr_hom ((Proj (grade K)).presheaf.map_id _) p
  change (Scheme.ΓSpecIso (B K A)).hom ((g K A).appLE (Z K) ⊤ hZ
    ((Proj (grade K)).presheaf.map ι.op p)) =
      e.symm (zToA K (originalCobleGammaP20_Z_degreeZero K)) at hRead
  rw [hI] at hRead
  have hU : e (q K A (u K A))=originalCobleCoframePolyFiniteA K :=
    (originalCobleDVRActualGammaAFrameCoeff_actual_section K A e he
      (originalCobleDVRActualGammaAFrameNativeRadius K)).trans A.radius
  exact hRead.trans ((congrArg e.symm (originalCobleGammaP20_dehom_readback_on_A K)).trans
    ((congrArg e.symm hU.symm).trans (e.symm_apply_apply _)))

end EPIPaperISexticProj.E0AlgebraicSpecialization
