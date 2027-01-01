import EPI.MomentComplete
import EPI.MomentChecks
import EPI.MomentReverse

/-! Nonzero rows carry both genus-two numerical tests. Outside the uniform windows the lower test holds at all layers and the upper test at every level. -/

namespace EPI.Tail.Middle
noncomputable section
set_option autoImplicit false
open Finset

open EPI.Moment

def Accepted (d m : ℕ) : Prop :=
  ∃ r : Row, r.d = d ∧ r.m = m ∧ Parameters d m r.a r.b (speed r.p r.q) ∧
    ShortSpan d m r.b ∧ r.Fast

variable {lo hi n z u l v t d m : ℕ} {rs : List Row}

theorem Full.accept (f : Full rs) (r : Roster lo hi rs)
    (w : (d,m) ∈ pairs rs \ tagged rs 0) : Accepted d m := by
  obtain ⟨i,j⟩ := mem_sdiff.mp w
  obtain ⟨x,y,rfl,rfl⟩ := in_pairs.mp i
  have s : x.skip = false := by
    by_contra! k
    exact j (in_tag.mpr ⟨x,y,by simp [Row.code,k],rfl,rfl⟩)
  obtain ⟨p,q⟩ := tests (Row.base (r.checked x y).2.2 s)
  exact ⟨x,rfl,rfl,p,q,f x y s⟩

theorem Complete.accept (h : Complete lo hi n 0 u l v t)
    (a : lo ≤ m) (b : m < hi) (s : Strip d m) : Accepted d m := by
  obtain ⟨_,rs,r,f,_,e,_⟩ := h
  have y := (r.tag_card 0).trans e
  apply f.accept r
  rw [card_eq_zero.mp y,sdiff_empty]
  exact r.exact.mpr ⟨a,b,s⟩

def PartitionFast (lo hi n z a : ℕ) : Prop :=
  ∃ all skip : Finset (ℕ × ℕ), all.card = n ∧ skip.card = z ∧ (all \ skip).card = a ∧
    skip ⊆ all ∧ (∀ d m : ℕ, (d,m) ∈ all ↔ lo ≤ m ∧ m < hi ∧ Strip d m) ∧
    (∀ d m, (d,m) ∈ skip → m < 8184) ∧ ∀ d m, (d,m) ∈ all \ skip → Accepted d m

theorem Complete.partition (p : Complete lo hi n z u l v t) : PartitionFast lo hi n z (n-z) := by
  obtain ⟨_,rs,r,f,i,j,_⟩ := p
  have y := (pairs_card r.unique).trans i
  have g := (r.tag_card 0).trans j
  refine ⟨pairs rs,tagged rs 0,y,g,?_,tag_subset _ _,fun _ _ => r.exact,?_,fun _ _ => f.accept r⟩
  · rw [card_sdiff_of_subset (tag_subset _ _),y,g]
  · intro d m h
    obtain ⟨x,w,c,rfl,rfl⟩ := in_tag.mp h
    apply Row.skipped (r.checked x w).2.2
    unfold Row.code at c
    split_ifs at c
    assumption

theorem Row.reverse {r : Row} (h : r.Upper) :
    Dominates r.a (capacity r.n (r.deg+1) r.highL r.quota) r.highR := by
  apply (reversed_dominance (B:=r.highT) ?_).mpr h.2
  intro i t
  unfold capacity highT Row.n
  rw [show r.a-1-(r.a-1-i)=i by omega]
  omega

end
end EPI.Tail.Middle
