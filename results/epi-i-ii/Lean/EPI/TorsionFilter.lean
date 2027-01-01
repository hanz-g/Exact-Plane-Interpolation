import EPI.CobleFamilyPencil

/-! A strict degree filtration lowers across multiplication by a transverse affine coordinate. Iteration uses no regularity of the curve. -/
namespace EPI.Incidence.Coble.Torsion
noncomputable section
set_option autoImplicit false
open Finset Module
variable {K T : Type*} [Field K] [CommRing T] [Algebra K T]
  {U V : ℕ → Submodule K T} {x g y : T} {d n r s : ℕ}

structure Strict (U : ℕ → Submodule K T) (x : T) : Prop where
  mono : Monotone U
  up : ∀ {d : ℕ} {u : T}, u ∈ U d → x*u ∈ U (d+1)
  drop : ∀ {d : ℕ} {u : T}, u ∈ U (d+1) → x*u ∈ U (d+1) → u ∈ U d

theorem Strict.power (h : Strict U x) (r : ℕ) (l : y ∈ U d) :
    x^r*y ∈ U (d+r) := by
  induction r with
  | zero => simpa
  | succ r ih =>
    rw [pow_succ',mul_assoc]
    exact h.up ih

theorem Strict.lower (h : Strict U x) (l : y ∈ U s) (m : x*y ∈ U (d+1)) :
    y ∈ U d := by
  induction s with
  | zero => exact h.mono (Nat.zero_le d) l
  | succ s ih =>
    rcases le_or_gt (s+1) d with t|t
    · exact h.mono t l
    exact ih (h.drop l (h.mono (by omega : d+1 ≤ s+1) m))

theorem Strict.lower_power (h : Strict U x) (l : y ∈ U s) (m : x^r*y ∈ U (d+r)) :
    y ∈ U d := by
  induction r with
  | zero => simpa using m
  | succ r ih =>
    rw [pow_succ',mul_assoc] at m
    exact ih (h.lower (h.power r l) m)

def Hit (U : ℕ → Submodule K T) (x : T) (d : ℕ) (y : T) :=
  ∃ r ∈ U d, ∃ s ∈ U d, x^d*r-s = y

theorem Strict.reflect_hit (h : Strict U x) (l : y ∈ U (d+d))
    (p : Hit U x (d+n) (x^n*y)) : Hit U x d y := by
  obtain ⟨u,a,v,b,e⟩ := p
  have w : x^n * (x^d*u-y) = v := by
    rw [mul_sub,← mul_assoc,← pow_add,add_comm n]
    rw [← e,sub_sub_cancel]
  have q : x^d*u-y ∈ U (d+n+d) := (U _).sub_mem (h.power d a)
    (h.mono (by omega : d+d ≤ d+n+d) l)
  have t : x^d*u-y ∈ U d := h.lower_power q (w.symm ▸ b)
  have z : x^d*u ∈ U (d+d) := by
    simpa using (U (d+d)).add_mem (h.mono (Nat.le_add_right d d) t) l
  exact ⟨u,h.lower_power a z,_,t,sub_sub_cancel _ _⟩

end
end EPI.Incidence.Coble.Torsion
