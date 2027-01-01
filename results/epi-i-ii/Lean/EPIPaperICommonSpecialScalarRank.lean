import EPIPaperICommonFibreChosenUpper
import Mathlib.RingTheory.Flat.Equalizer

/-! I, §7.5. A finite list of ideal tests commutes with flat scalar extension. Its dimension is unchanged over a larger field. -/

namespace EPI.FastChain.Specialization
noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry TensorProduct
universe u
variable {R S M N : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module S N]
  [IsScalarTower R S N]


section
/-! Preimages and finite intersections commute with a flat change of scalars, stated for the actual comparison maps. -/
open Submodule
variable {P Q : Type*} [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
    [Module S Q] [IsScalarTower R S Q] [Module.Flat R S]
    {ρ : M →ₗ[R] N} {σ : P →ₗ[R] Q}

theorem span_comap (h : IsBaseChange S ρ) (k : IsBaseChange S σ)
    (f : M →ₗ[R] P) (g : N →ₗ[S] Q) (c : ∀ x, σ (f x) = g (ρ x))
    (A : Submodule R P) :
    span S (ρ '' (A.comap f : Set M)) = (span S (σ '' (A : Set P))).comap g := by
  have comm (y : S ⊗[R] M) : k.equiv (f.baseChange S y) = g (h.equiv y) := by
    induction y with
    | tmul a m => rw [LinearMap.baseChange_tmul,k.equiv_tmul,h.equiv_tmul,c,_root_.map_smul]
    | add a b ha hb => rw [map_add,map_add,ha,hb,map_add,map_add]
  rw [h.span_image_eq_map_baseChange,k.span_image_eq_map_baseChange,baseChange_comap]
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨_,hx,comm x⟩
  rintro ⟨z,hz,r⟩
  obtain ⟨x,rfl⟩ := h.equiv.surjective y
  refine ⟨x,?_,rfl⟩
  have : f.baseChange S x = z := k.equiv.injective ((comm x).trans r.symm)
  exact (show f.baseChange S x ∈ A.baseChange S from this.symm ▸ hz)

theorem span_inter (h : IsBaseChange S ρ) {ι : Type*} [Fintype ι]
    (A : ι → Submodule R M) :
    span S (ρ '' ((⨅ i, A i) : Submodule R M)) = ⨅ i, span S (ρ '' (A i : Set M)) := by
  classical
  suffices ∀ s : Finset ι, span S (ρ '' ((⨅ i ∈ s, A i) : Submodule R M)) =
      ⨅ i ∈ s, span S (ρ '' (A i : Set M)) by simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using h.span_range_eq_top
  | @insert i s _ ih =>
    rw [Finset.iInf_insert,Finset.iInf_insert,h.span_image_inf_of_flat,ih]
end

section
/-! An extended ideal is the scalar span of the original ideal. This is also true for every ordinary power. -/
open Submodule
variable {A B : Type*} [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [Algebra S B] [Algebra A B]
    [IsScalarTower R S B] [IsScalarTower R A B]
    (h : Algebra.IsPushout R S A B)
include h

theorem span_ideal (I : Ideal A) :
    span S ((IsScalarTower.toAlgHom R A B).toLinearMap '' (I : Set A)) =
      (I.map (algebraMap A B)).restrictScalars S := by
  let f := algebraMap A B
  let D := span S (f '' (I : Set A))
  refine le_antisymm (span_le.mpr ?_) ?_
  · rintro _ ⟨a,ha,rfl⟩
    exact Ideal.mem_map_of_mem f ha
  intro y hy
  change y ∈ span B (f '' (I : Set A)) at hy
  suffices ∀ b : B, b * y ∈ D by simpa using this 1
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a,ha,rfl⟩ := hx
    intro b
    refine h.out.inductionOn b ?_ ?_ ?_
    · intro r
      change f r * f a ∈ D
      rw [← map_mul]
      exact subset_span ⟨_,I.mul_mem_left r ha,rfl⟩
    · intro s t ht
      rw [smul_mul_assoc]
      exact D.smul_mem s ht
    · intro s t hs ht
      rw [add_mul]
      exact D.add_mem hs ht
  | zero => simp
  | add x y _ _ hx hy =>
    intro b
    rw [mul_add]
    exact D.add_mem (hx b) (hy b)
  | smul r x _ hx =>
    intro b
    rw [smul_eq_mul,← mul_assoc]
    exact hx (b*r)
end

section
/-! A finite list of coefficient conditions in any ideals commutes with flat base change. Over fields the dimension is unchanged. -/
open Submodule
variable {A B : Type*} [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [Algebra S B] [Algebra A B]
    [IsScalarTower R S B] [IsScalarTower R A B]
    (h : Algebra.IsPushout R S A B)
variable {ρ : M →ₗ[R] N} (r : IsBaseChange S ρ)
include r

include h in
theorem span_tests [Module.Flat R S] {ι : Type*} [Fintype ι] (I : ι → Ideal A)
    (a : M →ₗ[R] (ι → A)) (b : N →ₗ[S] (ι → B))
    (c : ∀ m j, algebraMap A B (a m j) = b (ρ m) j)
    (P : Submodule R M) (Q : Submodule S N)
    (p : ∀ m, m ∈ P ↔ ∀ j, a m j ∈ I j)
    (q : ∀ n, n ∈ Q ↔ ∀ j, b n j ∈ (I j).map (algebraMap A B)) :
    span S (ρ '' (P : Set M)) = Q := by
  let f : ι → M →ₗ[R] A := fun j => (LinearMap.proj j).comp a
  let g : ι → N →ₗ[S] B := fun j => (LinearMap.proj j).comp b
  have hP : P = ⨅ j, ((I j).restrictScalars R).comap (f j) := by
    ext m
    rw [p,mem_iInf]
    rfl
  have hQ : Q = ⨅ j, (((I j).map (algebraMap A B)).restrictScalars S).comap (g j) := by
    ext n
    rw [q,mem_iInf]
    rfl
  rw [hP,hQ,span_inter r]
  refine iInf_congr fun j => ?_
  rw [span_comap r h.out (f j) (g j) (fun m => c m j)]
  exact congrArg (comap (g j)) (span_ideal h (I j))

theorem span_rank [Module.Flat R S] [StrongRankCondition S] [StrongRankCondition R]
    (P : Submodule R M) [Module.Free R P] :
    Module.finrank S (span S (ρ '' (P : Set M))) = Module.finrank R P := by
  rw [r.span_image_eq_map_baseChange,← (r.equiv.submoduleMap _).finrank_eq,
    ← (toBaseChange.toLinearEquiv S P).finrank_eq,Module.finrank_baseChange]
end

section
/-! Scalar comparison through an actual tensor identification, without imposing an extra scalar structure on the target. -/
variable {K L D G A B : Type*} [Field K] [Field L] [Algebra K L]
    [AddCommGroup D] [Module K D] [AddCommGroup G] [Module L G]
    [CommRing A] [CommRing B] [Algebra K A] [Algebra K B] [Algebra L B] [Algebra A B]
    [IsScalarTower K L B] [IsScalarTower K A B]
    (H : Algebra.IsPushout K L A B)
include H

theorem scalar_rank (F : L ⊗[K] D ≃ₗ[L] G) {ι : Type*} [Fintype ι] (I : ι → Ideal A)
    (a : D →ₗ[K] (ι → A)) (b : G →ₗ[L] (ι → B))
    (c : ∀ m j, algebraMap A B (a m j) = b (F (1 ⊗ₜ[K] m)) j)
    (P : Submodule K D) (Q : Submodule L G)
    (p : ∀ m, m ∈ P ↔ ∀ j, a m j ∈ I j)
    (q : ∀ n, n ∈ Q ↔ ∀ j, b n j ∈ (I j).map (algebraMap A B)) :
    Q = Submodule.span L ((fun x => F (1 ⊗ₜ[K] x)) '' (P : Set D)) ∧
    Module.finrank L Q = Module.finrank K P := by
  let : Module K G := Module.compHom _ (algebraMap K L)
  have : IsScalarTower K L G := .of_algebraMap_smul fun _ _ => rfl
  let ρ := F.toLinearMap.restrictScalars K ∘ₗ TensorProduct.mk K L D 1
  have h : IsBaseChange L ρ := IsBaseChange.of_equiv F (fun _ => rfl)
  have y := span_tests H h I a b c P Q p q
  exact ⟨y.symm,by rw [← y,span_rank h]⟩
end

end
end EPI.FastChain.Specialization
