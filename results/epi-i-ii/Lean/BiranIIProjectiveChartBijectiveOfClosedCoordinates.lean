import BiranIIPolynomialDeletePivot
import BiranIIProjectiveCoordinateChartBasis
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction

/-! Rigid affine comparison for a labelled Proj standard chart. Both
the Spec comparison and all constants/labelled ratios are literal. -/
namespace BiranII.ProjectiveChartBijectiveOfClosedCoordinates
open MvPolynomial HomogeneousLocalization AlgebraicGeometry CategoryTheory
open BiranII.PolynomialDeletePivot BiranII.ProjectiveCoordinateChartBasis
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u v

attribute [local instance] MvPolynomial.gradedAlgebra

variable {σ : Type v} {k Q : Type (max u v)} [CommRing k] [CommRing Q] (a : σ)
local notation "P" => (MvPolynomial σ k)
local notation "I" => (Ideal.span ({MvPolynomial.X a} : Set P))
local notation "D" => (MvPolynomial {b : σ // b ≠ a} k)
local notation "H" => (Away (MvPolynomial.homogeneousSubmodule σ k) (MvPolynomial.X a))

theorem labelled_quotient_map_bijective_over_ambient
    (χ : P →+* Q) (e : Spec (CommRingCat.of Q) ≅ Spec (CommRingCat.of (P ⧸ I)))
    (he : e.hom ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) =
      Spec.map (CommRingCat.ofHom χ)) :
    Function.Surjective χ ∧ RingHom.ker χ = I := by
  let f := Spec.fullyFaithful.preimageIso e
  let f' : CommRingCat.of (P ⧸ I) ≅ CommRingCat.of Q := f.unop
  have he' : Spec.map f'.hom = e.hom := Spec.fullyFaithful.map_preimage e.hom
  have hcat : CommRingCat.ofHom (Ideal.Quotient.mk I) ≫ f'.hom = CommRingCat.ofHom χ :=
    Spec.map_injective (by rw [Spec.map_comp, he', he])
  have h : f'.hom.hom.comp (Ideal.Quotient.mk I) = χ :=
    congrArg (fun j : CommRingCat.of P ⟶ CommRingCat.of Q => j.hom) hcat
  have hf : Function.Bijective f'.hom.hom := ConcreteCategory.bijective_of_isIso f'.hom
  constructor
  · rw [← h]
    exact hf.2.comp Ideal.Quotient.mk_surjective
  · rw [← h, RingHom.ker_comp_of_injective _ hf.1, Ideal.mk_ker]

theorem projective_chart_bijective_of_closed_coordinates
    (χ : P →+* Q) (hχ : Function.Surjective χ) (hI : RingHom.ker χ = I)
    (ψ : H →+* Q)
    (hC : ∀ r : k, ψ (algebraMap k H r) = χ (MvPolynomial.C r))
    (hX : ∀ b : {b : σ // b ≠ a},
      ψ (TauCeti.MvPolynomial.awayXRatio (R := k) a b.val) = χ (MvPolynomial.X b.val)) :
    Function.Bijective ψ := by
  let e : P ⧸ I ≃+* Q :=
    (Ideal.quotEquivOfEq hI.symm).trans (RingHom.quotientKerEquivOfSurjective hχ)
  have hE (z : P) : e (Ideal.Quotient.mk I z) = χ z := by
    rw [RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk, RingHom.quotientKerEquivOfSurjective_apply_mk]
  let B : P ⧸ I ≃+* D := polynomialDeletePivotEquiv a
  have hBC (r : k) : B.symm (MvPolynomial.C r) = Ideal.Quotient.mk I (MvPolynomial.C r) := by
    apply B.injective
    rw [B.apply_symm_apply, polynomialDeletePivotEquiv_mk]
    change MvPolynomial.C r = polynomialDeletePivot a (MvPolynomial.C r)
    exact (MvPolynomial.aeval_C _ _).symm
  have hBX (b : {b : σ // b ≠ a}) :
      B.symm (MvPolynomial.X b) = Ideal.Quotient.mk I (MvPolynomial.X b.val) := by
    apply B.injective
    rw [B.apply_symm_apply, polynomialDeletePivotEquiv_mk]
    exact (polynomialDeletePivot_X a b).symm
  let A : D ≃ₐ[k] H := projectiveCoordinateChartBasis a
  have hc : ψ.comp A.toRingHom = (B.symm.trans e).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change ψ (A (MvPolynomial.C r)) = e (B.symm (MvPolynomial.C r))
      rw [show A (MvPolynomial.C r) = algebraMap k H r from A.commutes r, hBC, hE]
      exact hC r
    · intro b
      change ψ (A (MvPolynomial.X b)) = e (B.symm (MvPolynomial.X b))
      rw [hBX, hE]
      exact (congrArg ψ (actual_projective_coordinate_chart_basis_variable a b)).trans (hX b)
  have hRight : Function.Bijective ((B.symm.trans e).toRingHom) := (B.symm.trans e).bijective
  have hComp : Function.Bijective (ψ.comp A.toRingHom) := hc.symm ▸ hRight
  exact ⟨fun x y hxy => by
      obtain ⟨u, rfl⟩ := A.surjective x
      obtain ⟨v, rfl⟩ := A.surjective y
      exact congrArg A (hComp.1 hxy),
    fun y => by
      obtain ⟨z, hz⟩ := hComp.2 y
      exact ⟨A z, hz⟩⟩

end
end BiranII.ProjectiveChartBijectiveOfClosedCoordinates
