import EPI.MomentPoles
import EPI.MiddleCounts

/-! Verified parameter tables with both fast tests. Every nonzero row has either the uniform test or a genuine matching certificate on each side. -/

namespace EPI.Tail.Middle
noncomputable section
set_option autoImplicit false
open Finset

open EPI.Moment

deriving instance DecidableEq for Row

def needs (r : Row) := !r.skip && !(decide r.Slopes && r.lower && r.upper)

def AllFast (rs : List Row) : Prop := ∀ r ∈ rs, r.Fast

theorem AllFast.nil : AllFast [] := by simp [AllFast]

theorem AllFast.cons {r : Row} {rs : List Row} (h : r.Fast) (t : AllFast rs) : AllFast (r::rs) := by
  intro x y
  rcases List.mem_cons.mp y with rfl|z
  · exact h
  exact t x z

def Full (rs : List Row) : Prop := ∀ r ∈ rs, r.skip = false → r.Fast

def Complete (lo hi n z u l v t : ℕ) : Prop :=
  lo ≤ hi ∧ ∃ rs, Roster lo hi rs ∧ Full rs ∧ rs.length = n ∧ countCode rs 0 = z ∧
    countCode rs 1 = u ∧ countCode rs 2 = l ∧ countCode rs 3 = v ∧ countCode rs 4 = t

variable {lo mid hi n z u l v t n' z' u' l' v' t' : ℕ}

theorem complete (rs : List Row) (e : check lo hi n z u l v t rs = true)
    {xs : List Row} (b : AllFast xs) (i : rs.filter needs = xs) :
    Complete lo hi n z u l v t := by
  obtain ⟨a,g⟩ := Bool.and_eq_true_iff.mp e
  obtain ⟨y,p⟩ := of_decide_eq_true g
  refine ⟨y,rs,verify a,?_,p⟩
  intro r w k
  by_cases s : needs r = true
  · apply b r
    rw [← i]
    exact List.mem_filter.mpr ⟨w,s⟩
  · have h : (decide r.Slopes && r.lower && r.upper) = true := by
      cases v : decide r.Slopes && r.lower && r.upper
      · exact (s (by simp [needs,k,v])).elim
      · rfl
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    exact ⟨h.1.1,Or.inl h.1.2,Or.inl h.2⟩

theorem Complete.census (p : Complete lo hi n z u l v t) : Census lo hi n z u l v t := by
  obtain ⟨i,rs,r,_,b⟩ := p
  exact ⟨i,rs,r,b⟩

theorem Complete.join (e : Complete lo mid n z u l v t) (f : Complete mid hi n' z' u' l' v' t') :
    Complete lo hi (n+n') (z+z') (u+u') (l+l') (v+v') (t+t') := by
  obtain ⟨a,rs,r,x,i,j,k,o,p,q⟩ := e
  obtain ⟨b,xs,s,y,i',j',k',o',p',q'⟩ := f
  refine ⟨a.trans b,rs++xs,r.join s a b,?_,?_⟩
  · intro t w
    exact (List.mem_append.mp w).elim (x t) (y t)
  · unfold countCode at *
    simp only [List.length_append,List.countP_append,i,j,k,o,p,q,i',j',k',o',p',q',and_self]

end
end EPI.Tail.Middle
