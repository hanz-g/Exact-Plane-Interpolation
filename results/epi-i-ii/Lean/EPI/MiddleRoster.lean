import EPI.MiddleRow

/-! Exact coverage of a half-open interval. The checker proves there is no unlisted degree in each gap, and disallows repeated orders. -/

namespace EPI.Tail.Middle
noncomputable section
set_option autoImplicit false
open Finset

open EPI.Roster.Five

def empty (lo hi : ℕ) := (List.range' lo (hi-lo)).all noCase

def scan (hi : ℕ) : ℕ → List Row → Bool
  | lo, [] => empty lo hi
  | lo, r :: rs =>
    decide (lo ≤ r.m ∧ r.m < hi) && empty lo r.m && r.valid && scan hi (r.m+1) rs

structure Roster (lo hi : ℕ) (rs : List Row) : Prop where
  checked : ∀ r ∈ rs, lo ≤ r.m ∧ r.m < hi ∧ r.valid = true
  unique : (rs.map Row.m).Nodup
  covers : ∀ d m : ℕ, lo ≤ m → m < hi → Strip d m → ∃ r ∈ rs, r.m = m ∧ r.d = d

variable {lo hi mid d m : ℕ} {rs xs : List Row}

theorem gap (b : empty lo hi = true) (l : lo ≤ m) (u : m < hi) (t : Strip d m) : False :=
  excluded t (List.all_eq_true.mp b m (List.mem_range'_1.mpr ⟨l,by omega⟩))

theorem verify (b : scan hi lo rs = true) : Roster lo hi rs := by
  induction rs generalizing lo with
  | nil =>
    exact ⟨by simp,by simp,fun _ _ i j t => (gap b i j t).elim⟩
  | cons r xs ih =>
    simp only [scan,Bool.and_eq_true,decide_eq_true_eq] at b
    obtain ⟨⟨⟨⟨l,u⟩,w⟩,a⟩,f⟩ := b
    have v := ih f
    constructor
    · intro y e
      rcases List.mem_cons.mp e with rfl|e
      · exact ⟨l,u,a⟩
      obtain ⟨h,t⟩ := v.checked y e
      exact ⟨by omega,t⟩
    · rw [List.map_cons,List.nodup_cons]
      refine ⟨?_,v.unique⟩
      intro t
      obtain ⟨y,e,h⟩ := List.mem_map.mp t
      have := (v.checked y e).1
      omega
    · intro d m i j t
      rcases lt_trichotomy m r.m with g|g|g
      · exact (gap w i g t).elim
      · subst m
        exact ⟨r,List.mem_cons_self,rfl,Int.ofNat_injective ((Row.strip a).unique t)⟩
      obtain ⟨y,e,h⟩ := v.covers d m g j t
      exact ⟨y,List.mem_cons_of_mem _ e,h⟩

theorem Roster.join (r : Roster lo mid rs) (s : Roster mid hi xs)
    (l : lo ≤ mid) (u : mid ≤ hi) : Roster lo hi (rs++xs) := by
  constructor
  · intro y e
    rcases List.mem_append.mp e with e|e
    · have ⟨a,b,c⟩ := r.checked y e
      exact ⟨a,by omega,c⟩
    · have ⟨a,b,c⟩ := s.checked y e
      exact ⟨by omega,b,c⟩
  · rw [List.map_append,List.nodup_append]
    refine ⟨r.unique,s.unique,?_⟩
    intro i e j f
    obtain ⟨x,h,rfl⟩ := List.mem_map.mp e
    obtain ⟨y,g,rfl⟩ := List.mem_map.mp f
    exact ne_of_lt (lt_of_lt_of_le (r.checked x h).2.1 (s.checked y g).1)
  · intro d m a b t
    rcases lt_or_ge m mid with h|h
    · obtain ⟨x,e,g⟩ := r.covers d m a h t
      exact ⟨x,List.mem_append_left _ e,g⟩
    · obtain ⟨x,e,g⟩ := s.covers d m h b t
      exact ⟨x,List.mem_append_right _ e,g⟩

end
end EPI.Tail.Middle
