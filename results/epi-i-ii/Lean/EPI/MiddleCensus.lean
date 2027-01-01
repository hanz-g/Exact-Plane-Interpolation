import EPI.MiddleRoster

/-! Exact branch counts compose by concatenation. The coded list in the computation is also the witness of coverage. -/

namespace EPI.Tail.Middle
noncomputable section
set_option autoImplicit false
open Finset

def countCode (rs : List Row) (c : ℕ) := rs.countP fun r => r.code == c

def Census (lo hi n z u l v t : ℕ) : Prop :=
  lo ≤ hi ∧ ∃ rs, Roster lo hi rs ∧ rs.length = n ∧ countCode rs 0 = z ∧ countCode rs 1 = u ∧
    countCode rs 2 = l ∧ countCode rs 3 = v ∧ countCode rs 4 = t

def check (lo hi n z u l v t : ℕ) (rs : List Row) : Bool :=
  scan hi lo rs && decide (lo ≤ hi ∧ rs.length = n ∧ countCode rs 0 = z ∧
    countCode rs 1 = u ∧ countCode rs 2 = l ∧ countCode rs 3 = v ∧ countCode rs 4 = t)

variable {lo mid hi n z u l v t n' z' u' l' v' t' : ℕ}

theorem certify (rs : List Row) (e : check lo hi n z u l v t rs = true) :
    Census lo hi n z u l v t := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp e
  obtain ⟨g,j⟩ := of_decide_eq_true b
  exact ⟨g,rs,verify a,j⟩

theorem Census.join (e : Census lo mid n z u l v t) (f : Census mid hi n' z' u' l' v' t') :
    Census lo hi (n+n') (z+z') (u+u') (l+l') (v+v') (t+t') := by
  obtain ⟨a,rs,r,i,j,k,o,p,q⟩ := e
  obtain ⟨b,xs,s,i',j',k',o',p',q'⟩ := f
  refine ⟨a.trans b,rs++xs,r.join s a b,?_⟩
  unfold countCode at *
  simp only [List.length_append,List.countP_append,i,j,k,o,p,q,i',j',k',o',p',q',and_self]

theorem Census.uniform (e : Census lo hi n z n l v t) (d m : ℕ)
    (a : lo ≤ m) (b : m < hi) (s : Strip d m) : Single d m := by
  obtain ⟨_,rs,r,i,_,j,_⟩ := e
  obtain ⟨x,g,rfl,rfl⟩ := r.covers d m a b s
  have u := List.countP_eq_length.mp (j.trans i.symm) x g
  exact Row.single (r.checked x g).2.2 (beq_iff_eq.mp u)

theorem Census.parameters (e : Census lo hi n 0 u l v t) (d m : ℕ)
    (a : lo ≤ m) (b : m < hi) (s : Strip d m) :
    ∃ (x y : ℕ) (w : ℚ), Parameters d m x y w ∧ ShortSpan d m y := by
  obtain ⟨_,rs,r,_,j,_⟩ := e
  obtain ⟨x,g,rfl,rfl⟩ := r.covers d m a b s
  have f := List.countP_eq_zero.mp j x g
  have i : x.skip = false := by
    by_contra! c
    apply f
    simp [Row.code,c]
  exact ⟨x.a,x.b,speed x.p x.q,tests (Row.base (r.checked x g).2.2 i)⟩

end
end EPI.Tail.Middle
