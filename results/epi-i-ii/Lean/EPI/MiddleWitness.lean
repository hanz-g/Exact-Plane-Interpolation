import EPI.MiddleNormalized
import EPI.MiddlePartition

/-! Unpack one checked list into distinct pairs with actual homogeneous poles, parameters and both Taylor ranks. Skipped pairs stay in the independent matrix range. -/

namespace EPI.Tail.Middle
noncomputable section
set_option autoImplicit false
open Finset

open EPI.Moment

namespace One

open EPI.Moment.Line Polynomial

structure Witness (r : Row) (P : Fin 3 → ℕ → ℤ) : Prop where
  tests : admissible r.a r.b r.p r.q
  parameters : Parameters r.d r.m r.a r.b (speed r.p r.q)
  span : ShortSpan r.d r.m r.b
  poles : Realization r P
  slopes : RationalPoles r P
  ready : Ready r

def AcceptedAt (d m : ℕ) :=
  ∃ r : Row, ∃ P : Fin 3 → ℕ → ℤ, r.d = d ∧ r.m = m ∧ Witness r P

variable {r : Row} {P : Fin 3 → ℕ → ℤ} {K : Type*} [Field K] [CharZero K] {b : Fin 3 → K}

theorem witness (g : r.valid = true) (s : r.skip = false) (v : valid r = true) :
    ∃ P, Witness r P := by
  have i := Row.base g s
  have w := tests i
  have a := of_decide_eq_true (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp i).1).1).1
  have u := ready v
  obtain ⟨P,k⟩ := realize u
  exact ⟨P,a,w.1,w.2,k,rational u a k,u⟩

theorem Witness.rank (w : Witness r P) (v : ∀ i, b i ≠ 0) :
    Function.Injective (testMap r P b r.deg) ∧ Function.Surjective (testMap r P b (r.deg+1)) ∧
      (Module.finrank K (LinearMap.ker (testMap r P b (r.deg+1))):ℤ) = r.a-defect r :=
  normalized w.ready w.tests w.poles v

def Partition (lo hi n z a : ℕ) :=
  ∃ all skipped : Finset (ℕ × ℕ), all.card = n ∧ skipped.card = z ∧
    (all \ skipped).card = a ∧ skipped ⊆ all ∧
    (∀ d m : ℕ, (d,m) ∈ all ↔ lo ≤ m ∧ m < hi ∧ Strip d m) ∧
    (∀ d m, (d,m) ∈ skipped → m < 8184) ∧ ∀ d m, (d,m) ∈ all \ skipped → AcceptedAt d m

variable {lo hi n z k t d m : ℕ}

theorem Done.partition (g : Done lo hi n z k t) : Partition lo hi n z (n-z) := by
  obtain ⟨_,rs,r,h,i,_,_,f⟩ := g
  let xs := rs.filter Row.skip
  have e : (pairs xs).card = z := by
    rw [pairs_card (r.unique.sublist (List.filter_sublist.map Row.m))]
    exact (List.countP_eq_length_filter ..).symm.trans i
  have l : pairs xs ⊆ pairs rs := by
    rintro ⟨d,m⟩ c
    obtain ⟨x,w,g⟩ := in_pairs.mp c
    exact in_pairs.mpr ⟨x,(List.mem_filter.mp w).1,g⟩
  have y := (pairs_card r.unique).trans h
  refine ⟨pairs rs,pairs xs,y,e,?_,l,fun _ _ => r.exact,?_,?_⟩
  · rw [card_sdiff_of_subset l,y,e]
  · intro d m j
    obtain ⟨x,u,rfl,rfl⟩ := in_pairs.mp j
    obtain ⟨a,b⟩ := List.mem_filter.mp u
    exact Row.skipped (r.checked x a).2.2 b
  intro d m j
  obtain ⟨b,c⟩ := mem_sdiff.mp j
  obtain ⟨x,w,rfl,rfl⟩ := in_pairs.mp b
  have v : x.skip = false := by
    by_contra! b
    exact c (in_pairs.mpr ⟨x,List.mem_filter.mpr ⟨w,by simpa using b⟩,rfl,rfl⟩)
  obtain ⟨P,p⟩ := witness (r.checked x w).2.2 v (f x w v)
  exact ⟨x,P,rfl,rfl,p⟩

theorem Done.accept (g : Done lo hi n 0 k t) (a : lo ≤ m) (b : m < hi) (s : Strip d m) :
    AcceptedAt d m := by
  obtain ⟨_,_,_,e,_,_,h,_,f⟩ := g.partition
  rw [card_eq_zero.mp e,sdiff_empty] at f
  exact f d m ((h d m).mpr ⟨a,b,s⟩)

end One

end
end EPI.Tail.Middle
