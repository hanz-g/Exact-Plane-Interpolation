import EPI.CobleStrict

/-! All real future causal directions orthogonal to the canonical class are nef under the projection bound. -/
namespace EPI.Incidence.Coble
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked
variable {L : Type*} [CommRing L] [LinearOrder L] [IsStrictOrderedRing L]
  {K : Type*} [Field K] {v : Ten → K × K} {a b : Div} {d e : L} {x y : Ten → L}

def pairing (d : L) (x : Ten → L) (a : Div) : L :=
  d*a.1 - ∑ i, x i * a.2 i

def Nef (v : Ten → K × K) (d : L) (x : Ten → L) :=
  ∀ ⦃a⦄, Effective v a → 0 ≤ pairing d x a

omit [LinearOrder L] [IsStrictOrderedRing L] in
theorem pairing_projection (t : ∑ i, x i = 3*d) (a : Div) :
    pairing d x (projection a) = pairing d x a := by
  have w (i : Ten) : (projection a).2 i = a.2 i - Kdot a := by
    simp [projection,canonical,sub_eq_add_neg]
  simp only [pairing,projection_degree,w,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,
    mul_sub,sum_sub_distrib,← sum_mul,t]
  ring

theorem Future.pairing_nonnegative (g : Future a) (p : 0 ≤ d)
    (h : ∑ i, (x i)^2 ≤ d^2) : 0 ≤ Coble.pairing d x a := by
  have q : 0 ≤ (a.1 : L) := by exact_mod_cast g.1.le
  have z := g.2
  rw [norm_formula,sub_nonneg] at z
  apply sub_nonneg.mpr
  exact lorentz p q h (by exact_mod_cast z)

theorem ProjectionBound.nef (g : ProjectionBound v) (p : 0 ≤ d)
    (h : ∑ i, (x i)^2 ≤ d^2) (t : ∑ i, x i = 3*d) : Nef v d x := by
  intro a s
  rw [← pairing_projection t]
  rcases (g s).cone with u|u
  · simp [u,pairing]
  exact u.pairing_nonnegative p h

theorem real_nef (g : ProjectionBound v) {r : ℝ} {m : Ten → ℝ}
    (p : 0 < r) (h : ∑ i, (m i)^2 = r^2) (t : ∑ i, m i = 3*r) :
    Nef v r m := g.nef p.le h.le t

theorem integer_nef (g : ProjectionBound v) (h : Future b) (t : Kdot b = 0)
    (s : Effective v a) : 0 ≤ pair b a := by
  have e : pair b (projection a) = pair b a := by
    unfold Kdot at t
    rw [projection,add_pair,scale_pair,t,mul_zero,add_zero]
  rw [← e]
  rcases (g s).cone with u|u
  · simp [u,pair]
  exact h.pairing u

end
end EPI.Incidence.Coble
