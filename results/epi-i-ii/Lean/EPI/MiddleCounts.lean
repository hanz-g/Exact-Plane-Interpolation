import EPI.MiddlePartition

/-! Statement of the certified partition. Direct rank conditions outside the joint window are deliberately separate. -/

namespace EPI.Tail.Middle
noncomputable section
set_option autoImplicit false
open Finset

def Partition (lo hi n z a u : ℕ) : Prop :=
  ∃ (all skipped accepted common : Finset (ℕ × ℕ)),
    all.card = n ∧ skipped.card = z ∧ accepted.card = a ∧ common.card = u ∧
    (∀ d m : ℕ, (d,m) ∈ all ↔ lo ≤ m ∧ m < hi ∧ Strip d m) ∧
    skipped ⊆ all ∧ accepted = all \ skipped ∧ common ⊆ accepted ∧
    (∀ d m, (d,m) ∈ skipped → m < 8184) ∧
    (∀ d m, (d,m) ∈ accepted →
      ∃ (x y : ℕ) (w : ℚ), Parameters d m x y w ∧ ShortSpan d m y) ∧
    ∀ d m, (d,m) ∈ common → Single d m

variable {lo hi n z u l v t : ℕ} {rs : List Row}

theorem Roster.tags_disjoint (r : Roster lo hi rs) :
    tagged rs 1 ⊆ pairs rs \ tagged rs 0 := by
  rintro ⟨d,m⟩ h
  refine mem_sdiff.mpr ⟨tag_subset _ _ h,?_⟩
  intro j
  obtain ⟨x,a,c,i,_⟩ := in_tag.mp h
  obtain ⟨y,b,g,k,_⟩ := in_tag.mp j
  have f := (List.nodup_map_iff_inj_on (r.unique.of_map Row.m)).mp r.unique
  have t := f x a y b (i.trans k.symm)
  subst y
  omega

theorem Census.partition (p : Census lo hi n z u l v t) : Partition lo hi n z (n-z) u := by
  obtain ⟨_,rs,r,i,j,k,_⟩ := p
  have f := (pairs_card r.unique).trans i
  have g := (r.tag_card 0).trans j
  refine ⟨pairs rs,tagged rs 0,pairs rs \ tagged rs 0,tagged rs 1,f,g,?_,
    (r.tag_card 1).trans k,fun _ _ => r.exact,tag_subset _ _,rfl,r.tags_disjoint,?_,
    fun _ _ => r.assigned,?_⟩
  · rw [card_sdiff_of_subset (tag_subset _ _),f,g]
  · intro d m h
    obtain ⟨x,y,c,rfl,rfl⟩ := in_tag.mp h
    apply Row.skipped (r.checked x y).2.2
    unfold Row.code at c
    split_ifs at c; assumption
  · intro d m h
    obtain ⟨x,y,c,rfl,rfl⟩ := in_tag.mp h
    exact Row.single (r.checked x y).2.2 c

end
end EPI.Tail.Middle
