import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! A separating family of rational points remains separating for
    coefficients in any algebra over the same field. -/
namespace BiranII
open Module TensorProduct
noncomputable section
variable {K A S X ι : Type*} [Field K] [CommRing A] [CommRing S]
  [Algebra K A] [Algebra K S]

def tensorEval (f : A →ₐ[K] S) : (A ⊗[K] S) →ₐ[K] S :=
  Algebra.TensorProduct.productMap f (AlgHom.id K S)

theorem tensor_coordinate (B : Basis ι K S) (f : A →ₐ[K] K)
    (x : A ⊗[K] S) (i : ι) :
    f ((B.baseChange A).repr x i) =
      B.repr (tensorEval ((Algebra.ofId K S).comp f) x) i := by
  refine x.inductionOn ?_ ?_
  · intro a b
    rw [B.baseChange_repr_tmul A, map_smul, tensorEval,Algebra.TensorProduct.productMap_apply_tmul]
    change _ = B.repr (algebraMap K S (f a) * b) i
    rw [← Algebra.smul_def,map_smul,Finsupp.smul_apply,smul_eq_mul,smul_eq_mul,mul_comm]
  · intro y z hy hz
    simp only [map_add,Finsupp.add_apply,hy,hz]

theorem tensor_separate (ev : X → A →ₐ[K] K) (h : ∀ a, (∀ p, ev p a = 0) → a = 0)
    (x : A ⊗[K] S) (hx : ∀ p, tensorEval ((Algebra.ofId K S).comp (ev p)) x = 0) :
    x = 0 := by
  let B := Basis.ofVectorSpace K S
  apply (B.baseChange A).repr.injective
  ext i
  rw [map_zero,Finsupp.zero_apply]
  apply h
  intro p
  rw [tensor_coordinate B (ev p),hx,map_zero,Finsupp.zero_apply]

end
end BiranII
