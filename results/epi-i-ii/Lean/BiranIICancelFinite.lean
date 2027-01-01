import BiranIIHorizontalSplit

/-! Cancelling regular functions and restricting a factorization to a
horizontal line. The vertical denominator need not split. -/
namespace BiranII
open Polynomial
noncomputable section
variable {K : Type*} [Field K] [Infinite K]
  {f g h : K × K → K}

theorem cancel_finite_plane (hf : finitePlane f) (hg : finitePlane g) (hh : finitePlane h)
    (hn : ∃ p, h p ≠ 0) (e : f * h = g * h) : f = g := by
  obtain ⟨i,c,rfl⟩ := hf
  obtain ⟨j,b,rfl⟩ := hg
  obtain ⟨k,a,rfl⟩ := hh
  obtain ⟨x,hx⟩ := upgrade_value (le_max_left i j) c
  obtain ⟨y,hy⟩ := upgrade_value (le_max_right i j) b
  have ha : a ≠ 0 := by
    obtain ⟨p,hp⟩ := hn
    intro h
    rw [h,value_zero] at hp
    exact hp rfl
  have he : x = y := cancel_plane ha (by rw [hx,hy,e])
  rw [← hx,← hy,he]

def alongX (Q : K[X]) : K × K → K := fun p => Q.eval p.1

theorem horizontal_zero (hf : finitePlane f) (Q : K[X]) (hQ : Q ≠ 0) (b : K)
    (e : ∀ t : K, f (t,b)*Q.eval t = 0) : ∀ t : K, f (t,b) = 0 := by
  obtain ⟨d,c,rfl⟩ := hf
  let P := planeLine (0,b) (1,0) c
  have hp (t : K) : P.eval t = planeValue c (t,b) := by
    unfold P
    rw [planeLine_eval]
    simp
  have h : P * Q = 0 := by
    apply Polynomial.funext
    intro t
    rw [eval_mul,hp,eval_zero,e]
  intro t
  rw [← hp,(mul_eq_zero.mp h).resolve_right hQ,eval_zero]

end
end BiranII
