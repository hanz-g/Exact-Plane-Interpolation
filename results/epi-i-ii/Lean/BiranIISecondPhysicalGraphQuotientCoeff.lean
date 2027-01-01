import BiranIISecondPhysicalGraphPivotRegular
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.TensorProduct.Quotient

/-! Exact translated polynomial coefficients through the same parameter-quotient diagram.
Flatness is that of the horizontal original chart map after base change, not of the cut. -/
namespace BiranII.SecondPhysicalGraphQuotientCoeff
open BiranII.OriginalTauRatioGraphPowers
open scoped TensorProduct
set_option autoImplicit false
noncomputable section
universe u

variable {C : Type u} [CommRing C] (B : Type u) [CommRing B]
abbrev P (C : Type u) [CommRing C] := MvPolynomial (Fin 2) C
variable [Algebra (P C) B]
variable (L : Ideal C)

abbrev parameterIdeal : Ideal (P C) :=
  L.map (MvPolynomial.C : C →+* P C)

abbrev chartCut := B ⧸ (parameterIdeal L).map (algebraMap (P C) B)

def cutPolynomialCoeff : P (C ⧸ L) →+* chartCut B L :=
  (algebraMap ((P C) ⧸ parameterIdeal L) (chartCut B L)).comp
    (MvPolynomial.quotientEquivQuotientMvPolynomial (σ := Fin 2) L).toRingHom

/-- The literal quotient by the extended ideal is the pushout along
the original quotient map. This fixed-ring proof has no local tensor
type aliases or ad hoc linear-equivalence scalar tower. -/
private theorem quotient_coefficient_flat
    {A D : Type u} [CommRing A] [CommRing D] [Algebra A D]
    [Module.Flat A D] (I : Ideal A) :
    (algebraMap (A ⧸ I) (D ⧸ I.map (algebraMap A D))).Flat := by
  let e := Algebra.TensorProduct.quotIdealMapEquivQuotTensor D I
  have h : Algebra.IsPushout A (A ⧸ I) D (D ⧸ I.map (algebraMap A D)) :=
    ⟨IsBaseChange.of_equiv e.symm.toLinearEquiv fun b ↦ e.symm_apply_eq.mpr
      (Algebra.TensorProduct.quotIdealMapEquivQuotTensor_mk D I b).symm⟩
  let _ : Algebra.IsPushout A D (A ⧸ I) (D ⧸ I.map (algebraMap A D)) := h.symm
  exact RingHom.Flat.isStableUnderBaseChange A D (A ⧸ I) (D ⧸ I.map (algebraMap A D))
    (RingHom.flat_algebraMap_iff.mpr inferInstance)

theorem cut_polynomial_coeff_flat [Module.Flat (P C) B] :
    (cutPolynomialCoeff B L).Flat := by
  exact RingHom.Flat.comp
    (RingHom.Flat.of_bijective
      (MvPolynomial.quotientEquivQuotientMvPolynomial (σ := Fin 2) L).bijective)
    (quotient_coefficient_flat (A := P C) (D := B) (parameterIdeal L))

/-- The original translated graph axes, with each original direction reduced by the same L. -/
def cutTranslatedGraphCoeff (q : Fin 2 → C) : P (C ⧸ L) →+* chartCut B L :=
  (cutPolynomialCoeff B L).comp
    (ratioOriginToGraph (C ⧸ L) (fun i => Ideal.Quotient.mk L (q i))).toRingHom

theorem cut_translated_graph_coeff_flat [Module.Flat (P C) B] (q : Fin 2 → C) :
    (cutTranslatedGraphCoeff B L q).Flat :=
  RingHom.Flat.comp
    (RingHom.Flat.of_bijective
      (ratioOriginToGraph (C ⧸ L) (fun i => Ideal.Quotient.mk L (q i))).bijective)
    (cut_polynomial_coeff_flat B L)

theorem cut_translated_graph_coeff_axis (q : Fin 2 → C) (i : Fin 2) :
    cutTranslatedGraphCoeff B L q (MvPolynomial.X i) =
      Ideal.Quotient.mk ((parameterIdeal L).map (algebraMap (P C) B))
        (algebraMap (P C) B (MvPolynomial.X i - MvPolynomial.C (q i))) := by
  let E := MvPolynomial.quotientEquivQuotientMvPolynomial (σ := Fin 2) L
  have hX : E (MvPolynomial.X i) =
      Ideal.Quotient.mk (parameterIdeal L) (MvPolynomial.X i) := by
    change MvPolynomial.eval₂ _ _ (MvPolynomial.X i) = _
    rw [MvPolynomial.eval₂_X]
  have hC : E (MvPolynomial.C (Ideal.Quotient.mk L (q i))) =
      Ideal.Quotient.mk (parameterIdeal L) (MvPolynomial.C (q i)) := by
    change MvPolynomial.eval₂ _ _ (MvPolynomial.C (Ideal.Quotient.mk L (q i))) = _
    rw [MvPolynomial.eval₂_C, Ideal.Quotient.lift_mk, RingHom.comp_apply]
  have hg : (ratioOriginToGraph (C ⧸ L) (fun i => Ideal.Quotient.mk L (q i))) (MvPolynomial.X i) =
      MvPolynomial.X i - MvPolynomial.C (Ideal.Quotient.mk L (q i)) :=
    ratio_origin_to_graph_X (C ⧸ L) (fun i => Ideal.Quotient.mk L (q i)) i
  change algebraMap (P C ⧸ parameterIdeal L) (chartCut B L)
      (E ((ratioOriginToGraph (C ⧸ L) (fun i => Ideal.Quotient.mk L (q i))) (MvPolynomial.X i))) = _
  rw [hg, map_sub, hX, hC, ← map_sub]
  rfl

end
end BiranII.SecondPhysicalGraphQuotientCoeff
