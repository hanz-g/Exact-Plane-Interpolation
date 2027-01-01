import Mathlib.RingTheory.Algebraic.LinearIndependent
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! Countable generation over an uncountable algebraically closed field:
the residue field of a maximal ideal has no transcendental elements. -/
namespace BiranII
open Cardinal
noncomputable section
universe u
variable {A K : Type u} [Field K] [CommRing A] [Algebra K A]

theorem countable_products {s : Set A} (hs : s.Countable) :
    (Submonoid.closure s : Set A).Countable := by
  let _ : Countable s := hs
  let f := fun l : List s => (l.map Subtype.val).prod
  apply (Set.countable_range f).mono
  intro x hx
  change x ∈ Submonoid.closure s at hx
  induction hx using Submonoid.closure_induction with
  | mem y hy => exact ⟨[⟨y,hy⟩],mul_one _⟩
  | one => exact ⟨[],rfl⟩
  | mul y z _ _ hy hz =>
    obtain ⟨a,rfl⟩ := hy
    obtain ⟨b,rfl⟩ := hz
    exact ⟨a++b,by simp only [f,List.map_append,List.prod_append]⟩

theorem countable_rank {s : Set A} (hs : s.Countable) :
    Module.rank K (Algebra.adjoin K s) ≤ ℵ₀ := by
  change Module.rank K (Algebra.adjoin K s).toSubmodule ≤ ℵ₀
  rw [Algebra.adjoin_eq_span]
  exact (rank_span_le _).trans (countable_products hs).le_aleph0

theorem residue_algebraic [Uncountable K] {L : Type u} [Field L] [Algebra K L]
    (h : Module.rank K L ≤ ℵ₀) : Algebra.IsAlgebraic K L := by
  constructor
  intro x
  by_contra g
  have ht : Transcendental K x := g
  exact (aleph0_lt_mk (α := K)).not_ge
    (ht.linearIndependent_sub_inv.cardinal_le_rank.trans h)

theorem countable_point [Uncountable K] [IsAlgClosed K] [Nontrivial A]
    (h : Module.rank K A ≤ ℵ₀) : Nonempty (A →ₐ[K] K) := by
  obtain ⟨m,hm⟩ := Ideal.exists_maximal A
  let _ : m.IsMaximal := hm
  let _ : Field (A ⧸ m) := Ideal.Quotient.field m
  let q := Ideal.Quotient.mkₐ K m
  have hq : Function.Surjective q := Ideal.Quotient.mkₐ_surjective K m
  let _ := residue_algebraic ((q.toLinearMap.rank_le_of_surjective hq).trans h)
  exact ⟨(IsAlgClosed.lift : (A ⧸ m) →ₐ[K] K).comp q⟩

end
end BiranII
