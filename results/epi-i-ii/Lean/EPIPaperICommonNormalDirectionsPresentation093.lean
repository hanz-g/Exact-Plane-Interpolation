import EPIPaperICommonNormalDirectionsBlocks093
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! I, 2.6. Reduction of the section complex at a simple kernel. -/

namespace EPI.Incidence.NormalDirections
noncomputable section
set_option autoImplicit false
open Module IsLocalRing
open scoped Classical
variable {R : Type*} [CommRing R] [IsRegularLocalRing R]
variable {ι : Type*} {J : ι → Type*}

section
/-! I, 2.6. The kernel and generator criterion over arbitrary local tests. -/
variable {A : Type*} [CommRing A] (f : R →+* A) (v : ι → maximalIdeal R)

/-- Entries of the unreplaced section column in the original local ring. -/
def testIdeal : Ideal R := Ideal.span (Set.range fun j => (v j : R))

def sectionColumn : A →ₗ[A] (ι → A) where
  toFun a j := a * f (v j)
  map_add' a b := funext fun _ => add_mul a b _
  map_smul' a b := funext fun _ => mul_assoc a b _

theorem baseChanged_testIdeal :
    (testIdeal v).map f = Ideal.span (Set.range fun j => f (v j)) := by
  rw [testIdeal, Ideal.map_span, ← Set.range_comp]
  rfl

/-- The kernel after base change includes every annihilator, even over
a nonreduced local test ring. No flatness assumption is required. -/
theorem kernel_column :
    LinearMap.ker (sectionColumn f v) = ((testIdeal v).map f).annihilator := by
  rw [baseChanged_testIdeal]
  ext a
  rw [LinearMap.mem_ker, Submodule.mem_annihilator_span]
  constructor
  · rintro h ⟨_,j,rfl⟩
    exact congrFun h j
  · intro h
    exact funext fun j => h ⟨_,j,rfl⟩

theorem testIdeal_zero :
    (testIdeal v).map f = ⊥ ↔ ∀ j, f (v j) = 0 := by
  rw [baseChanged_testIdeal, Ideal.span_eq_bot]
  exact ⟨fun h j => h _ ⟨j,rfl⟩, by rintro h _ ⟨j,rfl⟩; exact h j⟩

variable [IsLocalRing A]

theorem lift_generator_iff :
    (∃ a, a ∈ LinearMap.ker (sectionColumn f v) ∧ residue A a = 1) ↔
      (testIdeal v).map f = ⊥ := by
  rw [testIdeal_zero]
  constructor
  · rintro ⟨a,h,r⟩ j
    have u : IsUnit a := (residue_ne_zero_iff_isUnit a).mp (by rw [r]; exact one_ne_zero)
    exact u.mul_right_eq_zero.mp (congrFun (LinearMap.mem_ker.mp h) j)
  · intro h
    refine ⟨1, LinearMap.mem_ker.mpr (funext fun j => ?_),map_one _⟩
    exact (one_mul _).trans (h j)
end

section
/-! I, 2.6. Simultaneous lifting and completion of columns. -/
open scoped TensorProduct
variable {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
  [Module.Free R M] [Module.Free R N] [Module.Finite R M] [Module.Finite R N]

/-- A choice of lifts of a basis of the special fibre is a basis upstairs. -/
theorem lifted_basis (b : Basis ι (ResidueField R) (ResidueField R ⊗[R] M))
    (v : ι → M) (h : ∀ i, 1 ⊗ₜ[R] v i = b i) :
    ∃ e : Basis ι R M, ∀ i, e i = v i := by
  have := finitePresentation_of_projective R M
  have z : (TensorProduct.mk R (ResidueField R) M 1) ∘ v = ⇑b := funext h
  apply exists_basis_of_basis_baseChange v
  · rw [z]; exact b.linearIndependent
  · rw [z]; exact b.span_eq
  · exact Flat.rTensor_preserves_injective_linearMap _ (Submodule.injective_subtype _)

theorem lift_basis (b : Basis ι (ResidueField R) (ResidueField R ⊗[R] M)) :
    ∃ e : Basis ι R M, ∀ i, 1 ⊗ₜ[R] e i = b i := by
  choose v hv using fun i => TensorProduct.mk_surjective R M (ResidueField R)
    residue_surjective (b i)
  obtain ⟨e,he⟩ := lifted_basis b v hv
  exact ⟨e,fun i => by rw [he]; exact hv i⟩

/-- We can keep the given columns themselves when completing the
target basis. This cancels the unit block without choosing a minor. -/
theorem complete_columns {v : ι → N}
    (h : LinearIndependent (ResidueField R)
      (fun i => (1 : ResidueField R) ⊗ₜ[R] v i)) :
    ∃ (s : Set (ResidueField R ⊗[R] N)) (e : Basis (ι ⊕ s) R N),
        ∀ i, e (.inl i) = v i := by
  let b := Basis.sumExtend h
  choose w hw using fun j : Basis.sumExtendIndex h =>
    TensorProduct.mk_surjective R N (ResidueField R) residue_surjective (b (.inr j))
  have t : ∀ i, (1 : ResidueField R) ⊗ₜ[R] Sum.elim v w i = b i := by
    rintro (i|j)
    · exact (extend_entry h i).symm
    · exact hw j
  obtain ⟨e,he⟩ := lifted_basis b _ t
  exact ⟨_,e,fun i => he (.inl i)⟩
end

section
/-! I, 2.6. Cancellation using a chosen basis of the special kernel. -/
variable {k V W : Type*} [Field k] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]

/-- Adapt a basis to the kernel and retain all its chosen generators. -/
theorem split_kernel (g : V →ₗ[k] W) (b : Basis ι k (LinearMap.ker g)) :
    ∃ (s : Set V) (e : Basis (ι ⊕ s) k V),
      (∀ i, e (.inl i) = b i) ∧ LinearIndependent k (fun j => g (e (.inr j))) := by
  let u : ι → V := fun i => b i
  have h : LinearIndependent k u := b.linearIndependent.map' g.ker.subtype
    (LinearMap.ker_eq_bot.mpr (Submodule.injective_subtype _))
  let e := Basis.sumExtend h
  have a : ∀ i, e (.inl i) = b i := fun i => extend_entry h i
  refine ⟨_,e,a,?_⟩
  have z : Submodule.span k (Set.range (e ∘ Sum.inl)) = g.ker := by
    have t : e ∘ Sum.inl = g.ker.subtype ∘ b := funext a
    rw [t,Set.range_comp,← Submodule.map_span,b.span_eq,Submodule.map_top,
      Submodule.range_subtype]
  obtain ⟨_, r, d⟩ := linearIndependent_sum.mp e.linearIndependent
  rw [z] at d
  exact r.map d.symm

open scoped TensorProduct
variable {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
  [Module.Free R M] [Module.Free R N] [Module.Finite R M] [Module.Finite R N]

def special (f : M →ₗ[R] N) := f.baseChange (ResidueField R)

/-- For a two-term complex we obtain a block of identities from the
special fibre. Both bases live on the original local ring. -/
theorem cancel_units (f : M →ₗ[R] N)
    (b : Basis ι (ResidueField R) (LinearMap.ker (special f))) :
    ∃ (s : Set (ResidueField R ⊗[R] M)) (t : Set (ResidueField R ⊗[R] N))
      (e : Basis (ι ⊕ s) R M) (d : Basis (s ⊕ t) R N),
        (∀ i, (1 : ResidueField R) ⊗ₜ[R] e (.inl i) = b i) ∧
        ∀ j, f (e (.inr j)) = d (.inl j) := by
  obtain ⟨s,u,h,z⟩ := split_kernel (special f) b
  obtain ⟨e,he⟩ := lift_basis u
  have li : LinearIndependent (ResidueField R)
      (fun j => (1 : ResidueField R) ⊗ₜ[R] f (e (.inr j))) := by
    simpa only [special, ← LinearMap.baseChange_tmul,he] using z
  obtain ⟨t,d,hd⟩ := complete_columns (v:=fun j => f (e (.inr j))) li
  exact ⟨s,t,e,d,fun i => (he _).trans (h i),fun j => (hd j).symm⟩
end

section
/-! I, 2.6. A single column in the maximal ideal, of the correct size. -/
open scoped TensorProduct
variable {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
  {I L : Type*} {f : M →ₗ[R] N}

/-- A presentation adapted to a generator of the one-dimensional
special kernel. No choices of coordinates on the pivot block enter the
remaining column. -/
structure Reduction (f : M →ₗ[R] N) (I L : Type*) where
  source : Basis (Fin 1 ⊕ I) R M
  target : Basis (I ⊕ L) R N
  pivot : ∀ i, f (source (.inr i)) = target (.inl i)
  closed : (1 : ResidueField R) ⊗ₜ[R] f (source (.inl 0)) = 0

theorem single_column [Module.Free R M] [Module.Free R N] [Module.Finite R M]
    [Module.Finite R N] (h : finrank (ResidueField R) (LinearMap.ker (special f)) = 1) :
    ∃ (s : Set (ResidueField R ⊗[R] M)) (t : Set (ResidueField R ⊗[R] N)),
      Nonempty (Reduction f s t) := by
  have := Free.of_divisionRing (ResidueField R) (LinearMap.ker (special f))
  let b := finBasisOfFinrankEq (ResidueField R) (LinearMap.ker (special f)) h
  obtain ⟨s,t,e,d,hb,hd⟩ := cancel_units f b
  refine ⟨s,t,⟨⟨e,d,hd,?_⟩⟩⟩
  rw [← LinearMap.baseChange_tmul,hb]
  exact (b 0).property

variable (D : Reduction f I L)

def Reduction.value (u : I ⊕ L) : R :=
  D.target.repr (f (D.source (.inl 0))) u

theorem Reduction.value_mem (u : I ⊕ L) :
    D.value u ∈ maximalIdeal R := by
  have h := congrArg (fun y => ((D.target.baseChange (ResidueField R)).repr y) u) D.closed
  rw [Basis.baseChange_repr_tmul,Algebra.smul_def,mul_one,map_zero,Finsupp.zero_apply] at h
  exact (residue_eq_zero_iff _).mp h

def Reduction.column (j : L) : maximalIdeal R :=
  ⟨D.value (.inr j), D.value_mem _⟩

include D in
theorem Reduction.dimension [Finite I] [Finite L]
    (h : finrank (ResidueField R) (LinearMap.ker (special f)) = 1) :
    Nat.card L = finrank (ResidueField R)
      ((ResidueField R ⊗[R] N) ⧸ LinearMap.range (special f)) := by
  let e := D.source.baseChange (ResidueField R)
  let d := D.target.baseChange (ResidueField R)
  have := Module.Finite.of_basis e
  have := Module.Finite.of_basis d
  have u := LinearMap.finrank_range_add_finrank_ker (special f)
  have v := Submodule.finrank_quotient_add_finrank (LinearMap.range (special f))
  rw [h, finrank_eq_nat_card_basis e,Nat.card_sum,Nat.card_fin] at u
  rw [finrank_eq_nat_card_basis d,Nat.card_sum] at v
  omega
end

end
end EPI.Incidence.NormalDirections
