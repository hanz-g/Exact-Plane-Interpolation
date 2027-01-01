import EPIPaperICommonSymmetricCubicRankTest

/-! Upper semicontinuity from arbitrary scalar equations on a fixed finite space -/

namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
universe u v
open CategoryTheory AlgebraicGeometry TopologicalSpace
open Scheme.Modules IsLocalRing
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open scoped AlgebraicGeometry Polynomial
variable {K : Type u} [Field K] {X Y : Scheme.{u}}
open Hartogs
attribute [local instance] Hartogs.over openAlgebra globalSectionsBaseModule
attribute [local instance 2100] Field.toCommRing
open Filter
variable {ι : Type v}
variable {σ : Type}
open scoped Topology

variable {A B C D : Type u} [AddCommGroup A] [AddCommGroup B]
  [AddCommGroup C] [AddCommGroup D] [Module K A] [Module K B] [Module K C] [Module K D]
open Module

variable (a : σ → K) (F : (σ → K) → A → Prop)

section
/-! Polynomial families of scalar equations imposed on a moving space, with no bound on the number of equations -/
namespace AffineParameters

theorem scalar.mul {f g : (σ → K) → K} (u : scalar f) (v : scalar g) :
    scalar fun t => f t * g t := by
  obtain ⟨p,x⟩ := u
  obtain ⟨q,y⟩ := v
  exact ⟨p*q,fun t => by rw [map_mul,x,y]⟩

def tests : Submodule K (Module.Dual K A) where
  carrier := {l | ∃ L : (σ → K) → (A →ₗ[K] K), L a = l ∧
    (∀ x, scalar fun t => L t x) ∧ ∀ t x, F t x → L t x = 0}
  zero_mem' := ⟨fun _ => 0,rfl,fun _ => scalar.const _,fun _ _ _ => rfl⟩
  add_mem' := by
    rintro _ _ ⟨L,rfl,h,u⟩ ⟨M,rfl,k,v⟩
    exact ⟨fun t => L t + M t,rfl,fun x => (h x).add (k x),fun t x y => by
      rw [LinearMap.add_apply,u t x y,v t x y,add_zero]⟩
  smul_mem' := by
    rintro s _ ⟨L,rfl,h,u⟩
    exact ⟨fun t => s • L t,rfl,fun x => (scalar.const s).mul (h x),fun t x y => by
      rw [LinearMap.smul_apply,u t x y,smul_zero]⟩

theorem all_tests [Module.Finite K A]
    (z : ∀ x : A, x ≠ 0 → ∃ l ∈ tests a F, l x ≠ 0) : tests a F = ⊤ := by
  by_contra n
  obtain ⟨f,h,g⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.mpr n)
    inferInstance
  obtain ⟨x,rfl⟩ := (Module.bijective_dual_eval K A).surjective f
  have v : x ≠ 0 := fun k => h (by rw [k,map_zero])
  obtain ⟨l,u,y⟩ := z x v
  apply y
  exact (Submodule.mem_bot K).mp (g ▸ (show Module.Dual.eval K A x l ∈
    (tests a F).map (Module.Dual.eval K A x) from ⟨l,u,rfl⟩))
end AffineParameters
end

section
/-! A finite choice of equations keeps detecting all nonzero vectors near the initial point -/
namespace AffineParameters

theorem scalar.sum (I : Finset ι) (f : ι → (σ → K) → K)
    (h : ∀ i, scalar (f i)) : scalar (fun t => ∑ i ∈ I, f i t) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact scalar.const 0
  | @insert i I e ih =>
    simp only [Finset.sum_insert e]
    exact (h i).add ih

theorem detect [Module.Finite K A]
    (z : ∀ x : A, x ≠ 0 → ∃ l ∈ tests a F, l x ≠ 0) :
    ∀ᶠ t in around a, ∀ x, F t x → x = 0 := by
  let b := finBasis K A
  have d (i : Fin (finrank K A)) : ∃ L : (σ → K) → (A →ₗ[K] K), L a = b.coord i ∧
      (∀ x, scalar fun t => L t x) ∧ ∀ t x, F t x → L t x = 0 := by
    change b.coord i ∈ tests a F
    rw [all_tests a F z]
    exact Submodule.mem_top
  choose v h k m using d
  let R := fun t => ∑ i, (v i t).smulRight (b i)
  have i : R a = LinearMap.id := by
    apply LinearMap.ext
    intro x
    simp only [R,h,LinearMap.sum_apply,LinearMap.smulRight_apply,Basis.coord_apply]
    exact b.sum_repr x
  have r : family R := by
    intro x f
    simp only [R,LinearMap.sum_apply,LinearMap.smulRight_apply,map_sum,f.map_smul,smul_eq_mul]
    exact scalar.sum _ (fun i t => v i t x * f (b i)) fun i => (k i x).mul (scalar.const _)
  obtain ⟨p,w,j⟩ := normalized a R i r
  apply principal.mpr
  refine ⟨p,by rw [w];exact one_ne_zero,?_⟩
  intro t e x f
  have u : Function.Surjective (R t) := by
    intro y
    obtain ⟨v,_,c⟩ := j (fun _ => (MvPolynomial.eval t p)⁻¹ • y) (fun _ => scalar.const _)
    exact ⟨v t,(c t).trans (smul_inv_smul₀ e _)⟩
  apply LinearMap.injective_iff_surjective.mpr u
  rw [map_zero]
  simp only [R,LinearMap.sum_apply,LinearMap.smulRight_apply,fun i => m i t x f,
    zero_smul,Finset.sum_const_zero]
end AffineParameters
end

section
/-! Upper semicontinuity from separating scalar equations on a fixed finite dimensional ambient space -/
namespace AffineParameters

theorem decreasing [Module.Finite K A] (U : (σ → K) → Submodule K A)
    (h : ∀ x : A, x ∉ U a → ∃ l ∈ tests a (fun t x => x ∈ U t), l x ≠ 0) :
    ∀ᶠ t in around a, finrank K (U t) ≤ finrank K (U a) := by
  obtain ⟨W,q⟩ := (U a).exists_isCompl
  let Z := fun t (x : W) => x.val ∈ U t
  have d : ∀ x : W, x ≠ 0 → ∃ l ∈ tests a Z, l x ≠ 0 := by
    intro x n
    have e : x.val ∉ U a := by
      intro f
      exact n (Subtype.ext (Submodule.disjoint_def.mp q.disjoint _ f x.property))
    obtain ⟨_,⟨L,rfl,b,c⟩,i⟩ := h x.val e
    exact ⟨(L a).comp W.subtype,
      ⟨fun t => (L t).comp W.subtype,rfl,fun x => b x.val,fun t x => c t x.val⟩,i⟩
  have m := Submodule.finrank_sup_add_finrank_inf_eq (U a) W
  rw [q.sup_eq_top,q.inf_eq_bot,finrank_top,finrank_bot,add_zero] at m
  filter_upwards [detect a Z d] with t k
  have y : Disjoint (U t) W := by
    apply Submodule.disjoint_def.mpr
    intro x z v
    exact congrArg Subtype.val (k ⟨x,v⟩ z)
  have b := Submodule.finrank_add_finrank_le_of_disjoint y
  omega

theorem scalar_test (R : (σ → K) → A →ₗ[K] B) (u : Submodule K B)
    (p : family R) (v : ∀ t x, F t x → R t x ∈ u)
    (x : A) (h : R a x ∉ u) :
    ∃ l ∈ tests a F, l x ≠ 0 := by
  obtain ⟨f,k,q⟩ := Submodule.exists_dual_map_eq_bot_of_notMem h inferInstance
  refine ⟨f.comp (R a),⟨fun t => f.comp (R t),rfl,fun y => p y f,?_⟩,k⟩
  intro t y r
  have e : f (R t y) ∈ u.map f := ⟨_,v t y r,rfl⟩
  rw [q,Submodule.mem_bot] at e
  exact e
end AffineParameters
end

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
