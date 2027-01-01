import EPIPaperICriticalOriginalProperRelativeClosedFatPointQuotient

/-! Keep each original Fin 10 label in the domain of the faithful map to
the true closed weighted scheme. No equality with all closed sections is used. -/
namespace EPIPaperI.CriticalOriginalProperRelativeClosedOrderedFatPointCRT
open AlgebraicGeometry CategoryTheory
open EPIPaperI.CriticalActualRelativeTenMarkCenter
open EPIPaperI.CriticalActualRelativeAffineReesGlobalSections
open EPIPaperI.CriticalProjectiveX0WeightFrame
open EPIPaperI.CriticalOriginalProperRelativeWeightedClosedSupport
open EPIPaperI.CriticalOriginalProperRelativeWeightedClosedLeftCartesian
open EPIPaperI.CriticalOriginalProperRelativeWeightedClosedHomogeneousScalar
open EPIPaperI.CriticalOriginalProperRelativeClosedFatPointQuotient
open EPIPaperI.CriticalOriginalRelativeNativeCutMarkedPower
open scoped AlgebraicGeometry BigOperators

set_option autoImplicit false
noncomputable section
universe u
variable {k : Type u} [Field k]
attribute [local instance] MvPolynomial.gradedAlgebra

abbrev sameOrderedFatPointFactor (p : Marks k) (n : Fin 10 → ℕ) (j : Fin 10) :
    Ideal (Plane k) := (mark p j) ^ n j

private theorem sameOrderedFatPointFactors_pairwise (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (n : Fin 10 → ℕ) :
    Pairwise (Function.onFun IsCoprime (sameOrderedFatPointFactor p n)) := by
  intro i j hij
  exact (marked_pairwise_coprime p hp hij).pow

private theorem sameOrderedFatPointProduct_eq_iInf (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (n : Fin 10 → ℕ) :
    originalClosedWeightedAffineJetIdeal p n = ⨅ j, sameOrderedFatPointFactor p n j := by
  apply SetLike.ext
  intro F
  exact (original_weighted_product_mem_iff_all_same_mark_powers p hp n F).trans Ideal.mem_iInf.symm

def actualClosedWeightedAffineCRT (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (n : Fin 10 → ℕ) :
    (Plane k ⧸ originalClosedWeightedAffineJetIdeal p n) ≃+*
      ∀ j : Fin 10, Plane k ⧸ sameOrderedFatPointFactor p n j :=
  (Ideal.quotEquivOfEq (sameOrderedFatPointProduct_eq_iInf p hp n)).trans
    (Ideal.quotientInfRingEquivPiQuotient (sameOrderedFatPointFactor p n)
      (sameOrderedFatPointFactors_pairwise p hp n))

theorem actualClosedWeightedAffineCRT_mk_apply (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (n : Fin 10 → ℕ) (F : Plane k) (j : Fin 10) :
    actualClosedWeightedAffineCRT p hp n
        (Ideal.Quotient.mk (originalClosedWeightedAffineJetIdeal p n) F) j =
      Ideal.Quotient.mk (sameOrderedFatPointFactor p n j) F := by
  let h := sameOrderedFatPointProduct_eq_iInf p hp n
  let f := Ideal.quotientInfRingEquivPiQuotient (sameOrderedFatPointFactor p n)
    (sameOrderedFatPointFactors_pairwise p hp n)
  calc
    _ = f ((Ideal.quotEquivOfEq h) (Ideal.Quotient.mk (originalClosedWeightedAffineJetIdeal p n) F)) j := rfl
    _ = f (Ideal.Quotient.mk (⨅ i, sameOrderedFatPointFactor p n i) F) j :=
      congrArg (fun a => f a j) (Ideal.quotEquivOfEq_mk h F)
    _ = _ := Ideal.quotientInfRingEquivPiQuotient_mk_apply (sameOrderedFatPointFactors_pairwise p hp n) F j

def actualClosedWeightedOrderedJetCoefficient (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (n : Fin 10 → ℕ) :
    (∀ j : Fin 10, Plane k ⧸ sameOrderedFatPointFactor p n j) →+*
      Γ((actualWeightedOnProperRelative p hp n).subscheme, ⊤) :=
  (actualClosedWeightedAffineQuotient p hp n).comp
    (actualClosedWeightedAffineCRT p hp n).symm.toRingHom

theorem actualClosedWeightedOrderedJetCoefficient_injective (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (n : Fin 10 → ℕ) :
    Function.Injective (actualClosedWeightedOrderedJetCoefficient p hp n) :=
  (actualClosedWeightedAffineQuotient_injective p hp n).comp
    (actualClosedWeightedAffineCRT p hp n).symm.injective

theorem actualClosedWeightedOrderedJetCoefficient_mk (p : Marks k)
    (hp : Function.Injective (centralMarks p)) (n : Fin 10 → ℕ) (F : Plane k) :
    actualClosedWeightedOrderedJetCoefficient p hp n
        (fun j => Ideal.Quotient.mk (sameOrderedFatPointFactor p n j) F) =
      (original_actual_weighted_closed_to_left p hp n).appTop (actualTopCoeff p F) := by
  let E := actualClosedWeightedAffineCRT p hp n
  let x := Ideal.Quotient.mk (originalClosedWeightedAffineJetIdeal p n) F
  have hE : E x = (fun j => Ideal.Quotient.mk (sameOrderedFatPointFactor p n j) F) :=
    funext (actualClosedWeightedAffineCRT_mk_apply p hp n F)
  have h := (congrArg E.symm hE.symm).trans (E.symm_apply_apply x)
  exact (congrArg (actualClosedWeightedAffineQuotient p hp n) h).trans
    (actualClosedWeightedAffineQuotient_mk p hp n F)

theorem actual_original_closed_homogeneous_scalar_factors_ordered_fat_points
    (p : Marks k) (hp : Function.Injective (centralMarks p)) (n : Fin 10 → ℕ)
    {D : ℕ} (H : planeGrading (Base k) D) :
    actual_original_closed_homogeneous_scalar p hp n H =
      actualClosedWeightedOrderedJetCoefficient p hp n (fun j =>
        Ideal.Quotient.mk (sameOrderedFatPointFactor p n j)
          (TauCeti.dehomogenize (R := Base k) (0 : Fin 3) H.val)) :=
  (actual_original_closed_homogeneous_scalar_same_polynomial p hp n H).trans
    (actualClosedWeightedOrderedJetCoefficient_mk p hp n _).symm

end
end EPIPaperI.CriticalOriginalProperRelativeClosedOrderedFatPointCRT
