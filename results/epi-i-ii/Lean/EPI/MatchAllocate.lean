import EPI.MatchDecrement

/-! Integral intersection with capacities. This proves the implication
(9.1) to (9.2) directly at the level of label counts. -/
namespace EPI.Matching
open Finset Module LinearMap
noncomputable section
set_option autoImplicit false

variable {I : Type*} [DecidableEq I]

variable [Fintype I] {i : I} {c x : I → ℕ} {f g : Finset I → ℕ} {a : ℕ}

def Feasible (f g : Finset I → ℕ) (c x : I → ℕ) : Prop :=
  x ≤ c ∧ (∀ X : Finset I, ∑ j ∈ X, x j ≤ f X) ∧ (∀ X : Finset I, ∑ j ∈ X, x j ≤ g X)

theorem use_lt (hc : 0 < c i) : ∑ j, useOne c i j < ∑ j, c j := by
  have h := used hc univ
  simp [mark] at h
  omega

omit [Fintype I] in
theorem Feasible.return_one (h : Feasible (debit f i) (debit g i) (useOne c i) x)
    (hc : 0 < c i) (pf : ∀ X, i ∈ X → 0 < f X) (pg : ∀ X, i ∈ X → 0 < g X) :
    Feasible f g c (release x i) := by
  refine ⟨release_le hc h.1,fun X => ?_,fun X => ?_⟩
  · rw [mark_sum,← debited pf X];exact Nat.add_le_add_right (h.2.1 X) _
  rw [mark_sum,← debited pg X];exact Nat.add_le_add_right (h.2.2 X) _

theorem allocate_full {c : I → ℕ} {f g : Finset I → ℕ} {a : ℕ} (hf : Submod f) (hg : Submod g)
    (zf : f ∅ = 0) (zg : g ∅ = 0) (h : Covers f g c a) :
    ∃ x, Feasible f g c x ∧ ∑ i, x i = a := by
  cases a with
  | zero =>
    exact ⟨fun _ => 0,⟨fun _ => Nat.zero_le _,by simp,by simp⟩,by simp⟩
  | succ a =>
    have ex : ∃ i, 0 < c i := by
      by_contra! u
      have b : ∀ i, c i = 0 := fun i => by have := u i;omega
      have e := h ∅ ∅
      simp [cost,zf,zg,spare,b] at e
    obtain ⟨i,hc⟩ := ex
    by_cases go : Covers f g (useOne c i) (a+1)
    · have q := allocate_full hf hg zf zg go
      obtain ⟨x,⟨l,hf',hg'⟩,z⟩ := q
      exact ⟨x,⟨l.trans (fun j => Nat.sub_le _ _),hf',hg'⟩,z⟩
    unfold Covers at go
    push Not at go
    obtain ⟨X,Y,b⟩ := go
    obtain ⟨l,u,v⟩ := h.forced hc b
    obtain ⟨rf,rg,t⟩ := h.decrement hf hg hc l u v
    have df : debit f i ∅ = 0 := by simp [debit,mark,zf]
    have dg : debit g i ∅ = 0 := by simp [debit,mark,zg]
    have q := allocate_full rf rg df dg t
    obtain ⟨x,e,z⟩ := q
    have l' : cost g f c Y X = a+1 := by rw [cost,add_comm (g Y),spare_comm];exact l
    refine ⟨release x i,e.return_one hc (h.positive hf hc l u v)
      (h.swap.positive hg hc l' v u),?_⟩
    rw [mark_sum,z]
    simp [mark]
termination_by ∑ i, c i
decreasing_by all_goals exact use_lt hc


theorem Feasible.upper (h : Feasible f g c x) (X Y : Finset I) :
    ∑ i, x i ≤ cost f g c X Y := by
  have m := h.2.1 X
  have n := h.2.2 Y
  have q : ∑ i ∈ univ \ (X ∪ Y), x i ≤ spare c X Y :=
    sum_le_sum (fun i _ => h.1 i)
  have e : ∑ j ∈ X ∪ Y, x j + ∑ j ∈ X ∩ Y, x j = ∑ j ∈ X, x j + ∑ j ∈ Y, x j := sum_union_inter
  have b := sum_sdiff (subset_univ (X ∪ Y)) (f:=x)
  unfold cost
  omega

theorem counts (hf : Submod f) (hg : Submod g) (mg : Monotone g)
    (zf : f ∅ = 0) (zg : g ∅ = 0) :
    (∃ x, Feasible f g c x ∧ ∑ i, x i = a) ↔
      ∀ X Y, Disjoint X Y → a ≤ cost f g c X Y := by
  constructor
  · rintro ⟨x,h,rfl⟩ X Y _
    exact h.upper X Y
  intro h
  apply allocate_full hf hg zf zg
  intro X Y
  have r := h X (Y \ X) disjoint_sdiff_self_right
  have e : X ∪ (Y \ X) = X ∪ Y := by ext;simp
  have l : g (Y \ X) ≤ g Y := mg sdiff_subset
  unfold cost spare at r ⊢
  rw [e] at r
  omega

end
end EPI.Matching
