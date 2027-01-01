import EPIPaperIActualInitialWeightPairPolynomialReadback
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Algebra.Module.Submodule.RestrictScalars

/-! The two actual local linear maps from the same degree-m homogeneous
forms, with their exact coefficient-reduction and weight quotient
representative formulas. Both are surjective. -/
namespace EPIPaperI.ActualInitialWeightIdeals
open MvPolynomial RingTheory.Sequence
set_option autoImplicit false
noncomputable section
universe u
variable {R : Type u} [CommRing R]

/-- The exact degree-m homogeneous coefficient reduction over the
actual curve quotient R/J, viewed as an R-linear map. -/
def initialWeightPolynomialReduction (J : Ideal R) (m : ℕ) :
    homogeneousSubmodule (Fin 2) R m →ₗ[R]
      (homogeneousSubmodule (Fin 2) (R ⧸ J) m).restrictScalars R :=
  let f : MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 2) (R ⧸ J) :=
    MvPolynomial.mapAlgHom (Ideal.Quotient.mkₐ R J)
  LinearMap.codRestrict ((homogeneousSubmodule (Fin 2) (R ⧸ J) m).restrictScalars R)
    (f.toLinearMap.comp (homogeneousSubmodule (Fin 2) R m).subtype) (by
      intro p
      change (p.val.map (Ideal.Quotient.mk J)).IsHomogeneous m
      exact p.property.map _)

theorem initialWeightPolynomialReduction_apply (J : Ideal R) (m : ℕ)
    (F : homogeneousSubmodule (Fin 2) R m) :
    (initialWeightPolynomialReduction J m F : MvPolynomial (Fin 2) (R ⧸ J)) =
      F.val.map (Ideal.Quotient.mk J) := rfl

theorem initialWeightPolynomialReduction_surjective (J : Ideal R) (m : ℕ) :
    Function.Surjective (initialWeightPolynomialReduction J m) := by
  intro Q
  obtain ⟨F,hF⟩ := MvPolynomial.map_surjective _ Ideal.Quotient.mk_surjective Q.val
  let P := homogeneousComponent m F
  have hP : P.IsHomogeneous m := homogeneousComponent_isHomogeneous _ _
  refine ⟨⟨P,hP⟩,Subtype.ext ?_⟩
  change P.map (Ideal.Quotient.mk J) = Q.val
  dsimp only [P]
  rw [map_homogeneousComponent,hF,homogeneousComponent_eq_self Q.property]

/-- The actual homogeneous polynomial is evaluated on x,t^ν and
multiplied by the same base remainder factor t^r. -/
def initialWeightPolynomialLayerNumerator (x t : R) (ν m r : ℕ) :
    homogeneousSubmodule (Fin 2) R m →ₗ[R] initialWeightIdeal x t ν (ν*m+r) :=
  let f : MvPolynomial (Fin 2) R →ₐ[R] R := aeval (initialWeightPair x t ν)
  let L : homogeneousSubmodule (Fin 2) R m →ₗ[R] R :=
    t^r • (f.toLinearMap.comp (homogeneousSubmodule (Fin 2) R m).subtype)
  LinearMap.codRestrict (initialWeightIdeal x t ν (ν*m+r) : Submodule R R) L (by
    intro F
    change t^r*F.val.eval (initialWeightPair x t ν) ∈ initialWeightIdeal x t ν (ν*m+r)
    exact initialWeightPair_homogeneous_eval_mem x t ν m r F.val F.property)

theorem initialWeightPolynomialLayerNumerator_apply (x t : R) (ν m r : ℕ)
    (F : homogeneousSubmodule (Fin 2) R m) :
    (initialWeightPolynomialLayerNumerator x t ν m r F : R) =
      t^r*F.val.eval (initialWeightPair x t ν) := rfl

def initialWeightPolynomialLayerMap (x t : R) (ν m r : ℕ) :
    homogeneousSubmodule (Fin 2) R m →ₗ[R]
      (↥(initialWeightIdeal x t ν (ν*m+r)) ⧸ initialWeightIdealLayerKernel x t ν (ν*m+r)) :=
  (initialWeightIdealLayerKernel x t ν (ν*m+r)).mkQ.comp
    (initialWeightPolynomialLayerNumerator x t ν m r)

theorem initialWeightPolynomialLayerMap_apply (x t : R) (ν m r : ℕ)
    (F : homogeneousSubmodule (Fin 2) R m) (b : initialWeightIdeal x t ν (ν*m+r))
    (hb : (b : R) = t^r*F.val.eval (initialWeightPair x t ν)) :
    initialWeightPolynomialLayerMap x t ν m r F =
      (initialWeightIdealLayerKernel x t ν (ν*m+r)).mkQ b := by
  change (initialWeightIdealLayerKernel x t ν (ν*m+r)).mkQ
    (initialWeightPolynomialLayerNumerator x t ν m r F) = _
  exact congrArg ((initialWeightIdealLayerKernel x t ν (ν*m+r)).mkQ)
    (Subtype.ext ((initialWeightPolynomialLayerNumerator_apply x t ν m r F).trans hb.symm))

theorem initialWeightPolynomialLayerMap_surjective (x t : R) (ν m r : ℕ) (hr : r < ν) :
    Function.Surjective (initialWeightPolynomialLayerMap x t ν m r) := by
  let Q := initialWeightIdealLayerKernel x t ν (ν*m+r)
  intro q
  obtain ⟨b,rfl⟩ := Q.mkQ_surjective q
  obtain ⟨F,hF,hb⟩ := initialWeightPair_homogeneous_eval_lift x t ν m r hr b.val b.property
  let P : homogeneousSubmodule (Fin 2) R m := ⟨F,hF⟩
  let a := initialWeightPolynomialLayerNumerator x t ν m r P
  refine ⟨P,?_⟩
  have hQ : b-a ∈ Q := by
    change (b : R)-(initialWeightPolynomialLayerNumerator x t ν m r P : R) ∈
      initialWeightIdeal x t ν (ν*m+r+1)
    rw [initialWeightPolynomialLayerNumerator_apply]
    exact hb
  have hz : Q.mkQ (b-a) = 0 := (Submodule.Quotient.mk_eq_zero Q).mpr hQ
  rw [map_sub,sub_eq_zero] at hz
  exact (initialWeightPolynomialLayerMap_apply x t ν m r P a
    (initialWeightPolynomialLayerNumerator_apply x t ν m r P)).trans hz.symm

end
end EPIPaperI.ActualInitialWeightIdeals
