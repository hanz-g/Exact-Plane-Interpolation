import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.RingTheory.IsTensorProduct

namespace BiranII.SecondReesQuotientTensorWitness
open scoped TensorProduct
set_option autoImplicit false
noncomputable section
universe u

variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
variable [Algebra R A] [Algebra R B]

theorem isBaseChange_of_surjective_exact_extended_kernel
    (I : Ideal R) [Algebra (R ⧸ I) B] [IsScalarTower R (R ⧸ I) B]
    (g : A →ₐ[R] B) (hg : Function.Surjective g)
    (hK : RingHom.ker g.toRingHom = I.map (algebraMap R A)) :
    IsBaseChange (R ⧸ I) g.toLinearMap := by
  let IA : Ideal A := I.map (algebraMap R A)
  let e₁ : (A ⧸ IA) ≃ₐ[R] A ⧸ RingHom.ker g.toRingHom :=
    Ideal.quotientEquivAlgOfEq R hK.symm
  let e₂ : (A ⧸ RingHom.ker g.toRingHom) ≃ₐ[R] B :=
    Ideal.quotientKerAlgEquivOfSurjective hg
  let eR : (A ⧸ IA) ≃ₐ[R] B := e₁.trans e₂
  let eS : (A ⧸ IA) ≃ₐ[R ⧸ I] B :=
    AlgEquiv.extendScalarsOfSurjective (S := R ⧸ I) Ideal.Quotient.mk_surjective eR
  let eT : (A ⧸ IA) ≃ₐ[R ⧸ I] (R ⧸ I) ⊗[R] A :=
    Algebra.TensorProduct.quotIdealMapEquivQuotTensor A I
  let e : (R ⧸ I) ⊗[R] A ≃ₐ[R ⧸ I] B := eT.symm.trans eS
  refine IsBaseChange.of_equiv e.toLinearEquiv ?_
  intro p
  change eS (eT.symm (1 ⊗ₜ[R] p)) = g p
  have hT : eT (Ideal.Quotient.mk IA p) = 1 ⊗ₜ[R] p :=
    Algebra.TensorProduct.quotIdealMapEquivQuotTensor_mk A I p
  rw [← hT, AlgEquiv.symm_apply_apply]
  change e₂ (e₁ (Ideal.Quotient.mk IA p)) = g p
  exact (congrArg e₂ (Ideal.quotientEquivAlgOfEq_mk R hK.symm p)).trans
    (Ideal.quotientKerAlgEquivOfSurjective_mk hg p)

end
end BiranII.SecondReesQuotientTensorWitness
