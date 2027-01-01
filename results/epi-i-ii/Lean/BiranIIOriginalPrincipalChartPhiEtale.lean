import BiranIIOriginalPrincipalRatioGraph
import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-! A true affine ratio map after the original base open is étale once its
actual over-original ratio arrow is flat. The same coefficient restriction
is an open immersion; no use of étaleness of the closed parameter fiber. -/
namespace BiranII.OriginalPrincipalChartPhiEtale
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalPrincipalRatioGraph
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

variable {k R : Type u} [Field k] [CommRing R] [Algebra k R]

private def chartCoeffArrow (C : CommRingCat.{u}) :
    C ⟶ CommRingCat.of (MvPolynomial (Fin 2) C) :=
  ConcreteCategory.ofHom (C := CommRingCat) (X := C)
    (Y := CommRingCat.of (MvPolynomial (Fin 2) C))
    (MvPolynomial.C : C →+* MvPolynomial (Fin 2) C)

theorem actual_principal_chart_phi_etale_from_original_ratio_readback
    {B : CommRingCat.{u}} (D : (Spec (CommRingCat.of R)).Opens)
    [IsAffine D.toScheme] (t : R) :
    let C : CommRingCat.{u} := Γ(D.toScheme, ⊤)
    let P : CommRingCat.{u} := CommRingCat.of (MvPolynomial (Fin 2) R)
    let Q : CommRingCat.{u} := CommRingCat.of (MvPolynomial (Fin 2) C)
    let uD : R →+* C := (originalPrincipalRatioCoeff D).hom
    let _parameter : Polynomial k →+* R := Polynomial.eval₂RingHom (algebraMap k R) t
    let _α : Spec C ⟶ Spec (CommRingCat.of R) := D.toScheme.isoSpec.inv ≫ D.ι
    let mD : Spec Q ⟶ Spec P := Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin 2) uD))
    let _cD : Spec Q ⟶ Spec C := Spec.map (chartCoeffArrow C)
    let _cR : Spec P ⟶ Spec (CommRingCat.of R) := Spec.map
      (CommRingCat.ofHom (MvPolynomial.C : R →+* MvPolynomial (Fin 2) R))
    ∀ (φ : Q →+* B) (eR : Spec B ⟶ Spec P) (_hBack : Spec.map (CommRingCat.ofHom φ) ≫ mD = eR)
      (_hFlat : Etale eR),
      let _ : Algebra Q B := φ.toAlgebra
      Algebra.Etale Q B := by
  intro C P Q uD parameter α mD cD cR φ eR hBack hFlat
  let bΦ : Q ⟶ B := CommRingCat.ofHom φ
  let eD : Spec B ⟶ Spec Q := Spec.map bΦ
  have HC : IsPullback mD cD cR α :=
    actual_original_principal_ratio_coefficient_cartesian (k := k) t D
  let _ : IsOpenImmersion α :=
    inferInstanceAs (IsOpenImmersion (D.toScheme.isoSpec.inv ≫ D.ι))
  let _ : IsOpenImmersion mD :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) HC.flip
      (inferInstance : IsOpenImmersion α)
  have hComm : eD ≫ mD = (𝟙 (Spec B)) ≫ eR :=
    hBack.trans (Category.id_comp eR).symm
  have hpull : IsPullback eD (𝟙 (Spec B)) mD eR :=
    IsPullback.of_vert_isIso_mono ⟨hComm⟩
  have hfSpec : Etale eD := MorphismProperty.of_isPullback (P := @Etale) hpull.flip hFlat
  have hfRing : φ.Etale := (HasRingHomProperty.Spec_iff (P := @Etale) (φ := bΦ)).mp hfSpec
  let _ : Algebra Q B := φ.toAlgebra
  exact RingHom.etale_algebraMap.mp hfRing

end
end BiranII.OriginalPrincipalChartPhiEtale
