import EPIEllipticSimpleJets

/-! Imposing the whole staircase at a principal rational point costs at most the sum of the lengths. -/
namespace EPI.Elliptic
noncomputable section
set_option autoImplicit false

open Finset Module LinearMap
variable {K : Type*} [Field K] {A : Type*} [CommRing A] [Algebra K A]
    {x : A} {I : Ideal A}

theorem SimpleIdeal.cost (h : SimpleIdeal K I)
    {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {ι : Type*} [Fintype ι] (Q : ι → V →ₗ[K] A) (u : ι → ℕ)
    (W : Submodule K V) (f : ∀ x, (∀ i, Q i x ∈ I ^ u i) → x ∈ W) :
    finrank K V ≤ finrank K W + ∑ i, u i := by
  choose v p using fun i => h.constraints (u i)
  let g : V →ₗ[K] ((i : ι) → Fin (u i) → K) :=
    LinearMap.pi fun i => LinearMap.pi fun j => (v i j).comp (Q i)
  have e : ker g ≤ W := by
    intro x a
    apply f
    intro i
    apply p i
    intro j
    exact congrFun (congrFun (mem_ker.mp a) i) j
  have b : finrank K (LinearMap.range g) ≤ ∑ i, u i := by
    apply (Submodule.finrank_le _).trans
    rw [Module.finrank_pi_fintype]
    simp
  have t := g.finrank_range_add_finrank_ker
  have s := Submodule.finrank_mono e
  omega

end
end EPI.Elliptic
