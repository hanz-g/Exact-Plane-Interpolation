import EPI.CobleWindow

/-! Simultaneous interpolation by the same points on an integral curve. The points can be required to have a nonzero first jet in a specified space. -/
namespace EPI.Incidence.Coble
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked
open Module
variable {K T : Type*} [Field K] [CommRing T] [Algebra K T] {n : ℕ}
  {U V Y : Submodule K T} {E : Fin n → T →ₐ[K] K}

def values (E : Fin n → T →ₐ[K] K) (U : Submodule K T) :
    U →ₗ[K] (Fin n → K) :=
  LinearMap.pi fun i => (E i).toLinearMap.domRestrict U

def Onto (E : Fin n → T →ₐ[K] K) (U : Submodule K T) :=
  Function.Surjective (values E U)

theorem kernel_member {M N : Type*} [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] [Module.Finite K N] (f : M →ₗ[K] N)
    (h : finrank K N < finrank K M) : ∃ x, x ≠ 0 ∧ f x = 0 := by
  by_contra! g
  apply not_le_of_gt h
  apply LinearMap.finrank_le_finrank_of_injective (f:=f)
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro x a
  by_contra l
  exact g _ l a

theorem vanish (E : Fin n → T →ₐ[K] K) (l : n < finrank K U) :
    ∃ x ∈ U, x ≠ 0 ∧ ∀ i, E i x = 0 := by
  obtain ⟨⟨x,h⟩,t,r⟩ := kernel_member (values E U) (by simpa)
  exact ⟨x,h,fun e => t (Subtype.ext e),fun i => congrFun r i⟩

theorem Onto.interpolate (h : Onto E U) (y : Fin n → K) :
    ∃ x ∈ U, ∀ i, E i x = y i := by
  obtain ⟨⟨x,t⟩,r⟩ := h y
  exact ⟨x,t,fun i => congrFun r i⟩

theorem Onto.cons (h : Onto E U) {p : T →ₐ[K] K} {x : T} (a : x ∈ U)
    (u : ∀ i, E i x = 0) (b : p x ≠ 0) : Onto (Fin.cons p E) U := by
  intro y
  obtain ⟨z,g,l⟩ := h.interpolate (y ∘ Fin.succ)
  let c := (y 0-p z)/p x
  refine ⟨⟨z+c • x,U.add_mem g (U.smul_mem c a)⟩,?_⟩
  funext i
  change (Fin.cons (α:= fun _ => T →ₐ[K] K) p E i) (z+c • x) = y i
  cases i using Fin.cases
  · simp [c,div_mul_cancel₀ _ b]
  simp [l,u]

theorem Onto.dimension [Module.Finite K U] (h : Onto E U) :
    n + finrank K (LinearMap.ker (values E U)) = finrank K U := by
  have t := (values E U).finrank_range_add_finrank_ker
  rwa [LinearMap.range_eq_top.mpr h,finrank_top,finrank_pi,Fintype.card_fin] at t

end
end EPI.Incidence.Coble
