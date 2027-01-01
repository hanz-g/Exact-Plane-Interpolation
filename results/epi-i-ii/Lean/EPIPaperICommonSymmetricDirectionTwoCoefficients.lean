import EPIPaperICommonSymmetricDirectionMixedRead
import Mathlib.RingTheory.Coprime.Lemmas

/-! Only the first and the last outgoing coefficient are needed. The source column is unimodular over any commutative ring -/
namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
universe u v
open Polynomial
variable {A : Type u} [CommRing A] {J : Ideal A} {u₀ : ℕ → ℕ}
variable {k m d : ℕ} {p : A[X]}

open TauCeti.SymmetricAlgebra (homogeneousSubmodule)
variable {V : ModuleCat.{u} A}


theorem first_coprime (b c : Module.Basis Bool A V) :
    IsCoprime (c.repr (b false) false) (c.repr (b false) true) := by
  refine ⟨b.repr (c false) false,b.repr (c true) false,?_⟩
  have v := congrArg (fun x => b.repr x false) (pair_split c (b false))
  simp only [map_add,map_smul,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,
    Module.Basis.repr_self,Finsupp.single_apply] at v
  rw [mul_comm,mul_comm (b.repr (c true) false)]
  exact v.symm

theorem from_two_coeffs {l : ℕ} {x r a : A} (t : IsCoprime x r)
    (one : a*(r*x^l*((l+1:ℕ):A)) ∈ J)
    (last : a*r^(l+1) ∈ J) : ((l+1:ℕ):A) * (a*r) ∈ J := by
  obtain ⟨u,v,k⟩ := t.pow (m:=l) (n:=l)
  let n : A := ((l+1:ℕ):A)
  have h : n*(a*r) = u*(a*(r*x^l*n)) + (v*n)*(a*r^(l+1)) := by
      rw [pow_succ]
      linear_combination -(n*(a*r))*k
  change n*(a*r) ∈ J
  rw [h]
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ one) (Ideal.mul_mem_left _ _ last)

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
