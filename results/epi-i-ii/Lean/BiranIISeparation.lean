import BiranIITensorPoints
import Mathlib.Algebra.MvPolynomial.Eval

/-! Evaluating a polynomial relation on a product of charts, one mark
    at a time. Every mark may move along its own formal arc. -/
namespace BiranII
open TensorProduct MvPolynomial
noncomputable section
variable {K A S X ι : Type*} [Field K] [CommRing A] [CommRing S]
  [Algebra K A] [Algebra K S] (ev : X → A →ₐ[K] K)

def separateOne [DecidableEq ι] (i : ι) (v : ι × A → S) (z : ι × A) :
    A ⊗[K] S := if z.1 = i then z.2 ⊗ₜ[K] 1 else 1 ⊗ₜ[K] v z

theorem separate_one_value [DecidableEq ι] (i : ι) (v : ι × A → S)
    (a : A →ₐ[K] S) (P : MvPolynomial (ι × A) K) :
    tensorEval a (aeval (separateOne (K := K) i v) P) =
      aeval (fun z : ι × A => if z.1 = i then a z.2 else v z) P := by
  rw [comp_aeval_apply]
  have e : (fun z : ι × A => tensorEval a (separateOne (K := K) i v z)) =
      (fun z => if z.1 = i then a z.2 else v z) := by
    funext z
    unfold separateOne
    split <;> simp [tensorEval]
  rw [e]

def mixedValues [DecidableEq ι] (σ : ι → A →ₐ[K] S) (I : Finset ι)
    (x : ι → X) (z : ι × A) : S :=
  if z.1 ∈ I then σ z.1 z.2 else algebraMap K S (ev (x z.1) z.2)

theorem mixed_zero [DecidableEq ι] (h : ∀ a, (∀ p, ev p a = 0) → a = 0)
    (σ : ι → A →ₐ[K] S) (P : MvPolynomial (ι × A) K)
    (hp : ∀ x : ι → X, aeval (fun z : ι × A => ev (x z.1) z.2) P = 0)
    (I : Finset ι) (x : ι → X) : aeval (mixedValues ev σ I x) P = 0 := by
  induction I using Finset.induction_on generalizing x with
  | empty =>
    have e := congrArg (Algebra.ofId K S) (hp x)
    rw [comp_aeval_apply,map_zero] at e
    have q : mixedValues ev σ ∅ x = (fun z : ι × A => (Algebra.ofId K S) (ev (x z.1) z.2)) := by
      funext z
      simp only [mixedValues,Finset.notMem_empty,ite_false]
      rfl
    rwa [q]
  | @insert i I hi ih =>
    let v := mixedValues ev σ I x
    let m := aeval (separateOne (K := K) i v) P
    have hm : m = 0 := by
      apply tensor_separate ev h
      intro p
      unfold m
      rw [separate_one_value]
      have e : (fun z : ι × A => if z.1 = i then ((Algebra.ofId K S).comp (ev p)) z.2 else v z) =
          mixedValues ev σ I (Function.update x i p) := by
        funext z; obtain ⟨j,a⟩ := z
        by_cases hj : j = i
        · subst j; simp [mixedValues,hi]
        · simp [mixedValues,v,hj]
      rw [e]
      exact ih _
    have e := congrArg (tensorEval (σ i)) hm
    unfold m at e
    rw [separate_one_value,map_zero] at e
    have z : (fun z : ι × A => if z.1 = i then σ i z.2 else v z) =
        mixedValues ev σ (insert i I) x := by
      funext z
      by_cases hz : z.1 = i
      · simp [mixedValues,hz]
      · simp [mixedValues,v,hz]
    rwa [z] at e

end
end BiranII
