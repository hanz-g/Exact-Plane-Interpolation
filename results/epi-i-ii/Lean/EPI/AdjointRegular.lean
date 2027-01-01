import EPI.AdjointShared

/-! A regular linear form at each sufficiently large degree of the
homogeneous complete intersection. Use two pencils, keeping the third
annihilation condition throughout the second separation. -/
namespace EPI.Adjoint
open BiranII Module LinearMap EPIOneMarkedRees EPI.Leading EPI.PolynomialJet MvPolynomial
noncomputable section
set_option autoImplicit false

variable {K : Type*} [Field K] {n k m d r : ℕ} {f g u v : R K}

variable {a b l : R K} {s t : K}

variable (hf : f ≠ 0) (hg : g ≠ 0) (h : IsRelPrime f g)
include hf hg h

theorem persists (e : f.totalDegree ≤ n) (p : Live f g n u) :
    ∃ z, Small z ∧ Live f g (n+1) (z*u) := by
  by_contra! w
  have i (z : R K) (c : Small z) : z*u ∈ pair f g (n+1) := by
    by_contra x
    exact w z c ⟨raise c p.1,x⟩
  exact p.2 (no_socle hf hg h e p.1 (by simpa using i 1 (small_one K))
    (i _ (small_x K 0)) (i _ (small_x K 1)))

theorem later (e : f.totalDegree ≤ n) (p : Shared f g a b l n) (x : n ≤ k) :
    Shared f g a b l k := by
  induction k, x using Nat.le_induction with
  | base => exact p
  | succ k t ih =>
    obtain ⟨v,y,i,j,w⟩ := ih
    obtain ⟨z,r,s⟩ := persists hf hg h (e.trans t) y
    exact ⟨z*v,s,transport f g r i,transport f g r j,transport f g r w⟩

theorem regular [Infinite K] (e : f.totalDegree ≤ n) :
    ∃ l : R K, Small l ∧ ∀ u ∈ cut K n, l*u ∈ pair f g (n+1) → u ∈ pair f g n := by
  by_contra! w
  have z (s : K) : ∃ u, Live f g (n+tri n) u ∧
      Killed f g (n+tri n) (motion (X 0) (X 1) s) u ∧ Killed f g (n+tri n) 1 u := by
    have x := small_motion (small_x K 0) (small_x K 1) s
    obtain ⟨k,j,i,c⟩ := common (f:=f) (g:=g) (l:=0) (n:=n) x (small_one K)
      (fun t => by
        obtain ⟨u,p,q,r⟩ := w _ (small_motion x (small_one K) t)
        exact ⟨u,⟨p,r⟩,q,by simp [Killed]⟩)
    obtain ⟨u,t,r,v,_⟩ := later hf hg h (e.trans j) c i
    exact ⟨u,t,r,v⟩
  obtain ⟨k,j,_,v,t,x,y,i⟩ := common (small_x K 0) (small_x K 1) z
  exact t.2 (no_socle hf hg h (by omega) t.1 (by simpa [Killed] using i) x y)

end
end EPI.Adjoint
