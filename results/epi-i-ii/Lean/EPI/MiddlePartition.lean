import EPI.MiddleCensus

/-! The witness lists count distinct pairs (d,m), not solver successes with repetition. Assigned pairs carry a reduced speed and the exact slow span. -/

namespace EPI.Tail.Middle
noncomputable section
set_option autoImplicit false
open Finset

def Row.pair (r : Row) := (r.d,r.m)
def pairs (rs : List Row) := (rs.map Row.pair).toFinset
def tagged (rs : List Row) (c : ℕ) := pairs (rs.filter fun r => r.code == c)

variable {lo hi d m n z u l v t : ℕ} {rs : List Row}

theorem in_pairs : (d,m) ∈ pairs rs ↔ ∃ r ∈ rs, r.m = m ∧ r.d = d := by
  simp only [pairs,List.mem_toFinset,List.mem_map,Row.pair,Prod.mk.injEq]
  simp [and_comm]

theorem in_tag {c : ℕ} :
    (d,m) ∈ tagged rs c ↔ ∃ r ∈ rs, r.code = c ∧ r.m = m ∧ r.d = d := by
  simp only [tagged,in_pairs,List.mem_filter,beq_iff_eq,and_assoc]

theorem tag_subset (rs : List Row) (c : ℕ) : tagged rs c ⊆ pairs rs := by
  rintro ⟨d,m⟩ h
  obtain ⟨r,w,_,y⟩ := in_tag.mp h
  exact in_pairs.mpr ⟨r,w,y⟩

theorem pairs_card (w : (rs.map Row.m).Nodup) : (pairs rs).card = rs.length := by
  have t : (rs.map Row.pair).Nodup := by
    apply List.Nodup.of_map Prod.snd
    rw [List.map_map]
    exact w
  rw [pairs,List.toFinset_card_of_nodup t,List.length_map]

theorem Roster.tag_card (r : Roster lo hi rs) (c : ℕ) : (tagged rs c).card = countCode rs c := by
  rw [countCode,List.countP_eq_length_filter]
  exact pairs_card (r.unique.sublist (List.filter_sublist.map Row.m))

theorem Roster.exact (r : Roster lo hi rs) :
    (d,m) ∈ pairs rs ↔ lo ≤ m ∧ m < hi ∧ Strip d m := by
  rw [in_pairs]
  constructor
  · rintro ⟨x,y,rfl,rfl⟩
    obtain ⟨a,b,c⟩ := r.checked x y
    exact ⟨a,b,Row.strip c⟩
  · exact fun h => r.covers d m h.1 h.2.1 h.2.2

theorem Roster.assigned (r : Roster lo hi rs) (i : (d,m) ∈ pairs rs \ tagged rs 0) :
    ∃ (a b : ℕ) (w : ℚ), Parameters d m a b w ∧ ShortSpan d m b := by
  obtain ⟨g,h⟩ := mem_sdiff.mp i
  obtain ⟨x,y,rfl,rfl⟩ := in_pairs.mp g
  have w : x.skip = false := by
    by_contra! j
    exact h (in_tag.mpr ⟨x,y,by simp [Row.code,j],rfl,rfl⟩)
  exact ⟨x.a,x.b,speed x.p x.q,tests (Row.base (r.checked x y).2.2 w)⟩

end
end EPI.Tail.Middle
