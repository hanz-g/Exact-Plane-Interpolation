import EPIPaperICommonChainFreeEnds
import Mathlib.LinearAlgebra.FreeModule.PID

/-! The rank bound from a lattice, the two central components and the intervening chain restrictions. -/

namespace EPI.FastChain
noncomputable section
set_option autoImplicit false
open Finset
variable {m n k r : ℕ} {a b t : ℤ} {c d e : ℕ → ℤ}

section
/-! The generic dimension is bounded by any special image with kernel contained in the uniformizer multiple. -/
open Module
open scoped TensorProduct
variable {R k F V W : Type*} [CommRing R] [Field k] [Field F]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module k W]
  {ρ : R →+* k} {π : R}

theorem independent {ι : Type*} [Fintype ι] (b : Basis ι R V)
    (φ : V →ₛₗ[ρ] W) (hρ : Function.Surjective ρ) (hp : ρ π = 0)
    (h : ∀ v, φ v = 0 → ∃ u, v = π • u) :
    LinearIndependent k (fun i => φ (b i)) := by
  classical
  refine Fintype.linearIndependent_iff.mpr fun g hg i => ?_
  choose f hf using fun j => hρ (g j)
  have he : φ (∑ j, f j • b j) = 0 := by
    rw [map_sum]
    simp only [map_smulₛₗ,hf]
    exact hg
  obtain ⟨u,hu⟩ := h _ he
  have ht := congrArg (b.coord i) hu
  simp only [map_sum,map_smul,Basis.coord_apply,Basis.repr_self,Finsupp.single_apply] at ht
  simp [smul_eq_mul,mul_ite] at ht
  rw [← hf i,ht,map_mul,hp,zero_mul]

theorem reduction_bound (F : Type*) [Field F] [Algebra R F] [Nontrivial R]
    [Free R V] [Module.Finite R V] [Module.Finite k W]
    (φ : V →ₛₗ[ρ] W) (hρ : Function.Surjective ρ) (hp : ρ π = 0)
    (h : ∀ v, φ v = 0 → ∃ u, v = π • u) :
    finrank F (F ⊗[R] V) ≤ finrank k W := by
  classical
  let b := Free.chooseBasis R V
  rw [finrank_baseChange,finrank_eq_card_basis b]
  exact (independent b φ hρ hp h).fintype_card_le_finrank
end

section
/-! Cancellation in the lattice imposes both invariance and truncated jets without any base change of H1. -/
open Module
open scoped TensorProduct
variable {R k F V W : Type*} [CommRing R] [Field k] [Field F]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module k W]
  {ρ : R →+* k} {π : R}

variable {U Z : Type*} [AddCommGroup U] [Module R U] [AddCommGroup Z] [Module k Z]
  [IsDomain R] [IsPrincipalIdealRing R] [Module.Finite R V]
  [IsTorsionFree R V] [IsTorsionFree R U]

theorem kernel_bound (F : Type*) [Field F] [Algebra R F]
    (g : V →ₗ[R] U) (p : V →ₛₗ[ρ] W) (j : W →ₗ[k] Z)
    [Module.Finite k (LinearMap.ker j)]
    (hρ : Function.Surjective ρ) (hπ : π ≠ 0) (hp : ρ π = 0)
    (hj : ∀ v, g v = 0 → j (p v) = 0)
    (h : ∀ v, g v = 0 → p v = 0 → ∃ u, v = π • u) :
    finrank F (F ⊗[R] (LinearMap.ker g)) ≤ finrank k (LinearMap.ker j) := by
  let q := (p.domRestrict (LinearMap.ker g)).codRestrict (LinearMap.ker j)
    (fun v => LinearMap.mem_ker.mpr (hj v (LinearMap.mem_ker.mp v.2)))
  refine reduction_bound F q hρ hp ?_
  intro v hv
  have ht := LinearMap.mem_ker.mp v.2
  have hx : p v = 0 := congrArg Subtype.val hv
  obtain ⟨u,hu⟩ := h _ ht hx
  rw [hu,map_smul,smul_eq_zero] at ht
  exact ⟨⟨u,LinearMap.mem_ker.mpr (ht.resolve_left hπ)⟩,Subtype.ext hu⟩
end

section
/-! Restrictions to both central components and to all the rational chains detect the special section. -/
open Module
open scoped TensorProduct
variable {R k F V W : Type*} [CommRing R] [Field k] [Field F]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module k W]
  {ρ : R →+* k} {π : R}

open Polynomial

theorem Section.zero {f : ℕ → k[X]} {L S : ℕ → kˣ} {v : ℕ → k}
    (h : Section n r L S v f) (h₀ : v 0 = 0) (he : v n = 0) :
    ∀ i < n, f i = 0 := by
  have hz : Section n r L S (fun _ => 0) (fun _ => 0) :=
    ⟨fun _ _ => by simp,fun _ _ => by simp,fun _ _ => by simp⟩
  exact h.unique hz h₀ he

/-- Data before imposing the jet conditions. On the second central component we
read the first restriction after applying the deck transformation. -/
structure Components (π : R) (τ : V →ₗ[R] V) (p : V →ₛₗ[ρ] W) (ι : Type*) where
  len : ι → ℕ
  pos : ι → ℕ
  L : ι → ℕ → kˣ
  S : ι → ℕ → kˣ
  node : V → ι → ℕ → k
  part : V → ι → ℕ → k[X]
  on_chain : ∀ v i, Section (len i) (pos i) (L i) (S i) (node v i) (part v i)
  at_ends : ∀ v, p v = 0 → p (τ v) = 0 →
    ∀ i, node v i 0 = 0 ∧ node v i (len i) = 0
  restriction : ∀ v, p v = 0 → p (τ v) = 0 →
    (∀ i j, j < len i → part v i j = 0) → ∃ w, v = π • w

theorem Components.divide {ι : Type*} {τ : V →ₗ[R] V} {p : V →ₛₗ[ρ] W}
    (C : Components π τ p ι) (v : V) (h : τ v = v) (hv : p v = 0) :
    ∃ w, v = π • w := by
  have he : p (τ v) = 0 := by rw [h,hv]
  refine C.restriction v hv he fun i => ?_
  obtain ⟨a,b⟩ := C.at_ends v hv he i
  exact (C.on_chain v i).zero a b
end

section
/-! The dimension of the invariant generic jet kernel is bounded by the special central jet kernel. -/
open Module
open scoped TensorProduct
variable {R k F V W : Type*} [CommRing R] [Field k] [Field F]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module k W]
  {ρ : R →+* k} {π : R}

variable {U Z : Type*} [AddCommGroup U] [Module R U] [AddCommGroup Z] [Module k Z]
  [IsDomain R] [IsPrincipalIdealRing R] [Module.Finite R V]
  [IsTorsionFree R V] [IsTorsionFree R U]

def constraints (τ : V →ₗ[R] V) (J : V →ₗ[R] U) :=
  (τ - LinearMap.id).prod J

omit [IsDomain R] [IsPrincipalIdealRing R] [Module.Finite R V]
  [IsTorsionFree R V] [IsTorsionFree R U] in
theorem constraints_zero (τ : V →ₗ[R] V) (J : V →ₗ[R] U) (v : V) :
    constraints τ J v = 0 ↔ τ v = v ∧ J v = 0 := by
  change (τ v-v,J v)=(0,0) ↔ _
  rw [Prod.mk.injEq,sub_eq_zero]

theorem Components.specialize (F : Type*) [Field F] [Algebra R F] [Flat R F]
    {ι : Type*} {τ : V →ₗ[R] V} {p : V →ₛₗ[ρ] W} (C : Components π τ p ι)
    (J : V →ₗ[R] U) (j : W →ₗ[k] Z) [Module.Finite k (LinearMap.ker j)]
    (hρ : Function.Surjective ρ) (hπ : π ≠ 0) (hp : ρ π = 0)
    (hj : ∀ v, τ v = v → J v = 0 → j (p v) = 0) :
    finrank F (LinearMap.ker ((constraints τ J).baseChange F)) ≤ finrank k (LinearMap.ker j) := by
  have e : (F ⊗[R] (LinearMap.ker (constraints τ J))) ≃ₗ[F]
      LinearMap.ker ((constraints τ J).baseChange F) :=
    LinearMap.tensorKerEquiv F F _
  rw [← e.finrank_eq]
  refine kernel_bound F _ p _ hρ hπ hp ?_ ?_
  · intro v h
    obtain ⟨a,b⟩ := (constraints_zero τ J v).mp h
    exact hj v a b
  intro v h
  exact C.divide v ((constraints_zero τ J v).mp h).1
end

end
end EPI.FastChain
