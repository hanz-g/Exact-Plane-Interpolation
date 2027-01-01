import EPIPaperICommonMovingAllEffective093
import EPIPaperICommonCapMaximum

/-! Both residual systems in the original coordinates. -/

namespace EPI.Mixed.Moving
noncomputable section
set_option autoImplicit false
open Finset Module EPI.Incidence.Coble EPI.Incidence.Marked
open EPI.PolynomialJet EPIOneMarkedRees EPI.Leading BiranII
open EPI.Incidence.Coble renaming norm → sqD
variable {K : Type*} [Field K] {v : Ten → K × K} {D A B C X Y : Div}

section
/-! Specialize to the two intersection coordinates of the residual systems. -/
variable [IsAlgClosed K]

/-- Residual bounds in intersection coordinates. No nonzero moving part or chosen general member
is required. -/
theorem lemma_C_4 (s : StrictBound v) (i : Function.Injective v)
    (a : Primitive X) (g : pair X Y = 9) (y : Kdot Y = 0)
    {L S : ℝ} (u : (pair D X:ℝ) ≤ 3*S) (w : (pair D Y:ℝ) ≤ 3*L)
    (h : Effective v D) :
    0 ≤ sqD (projection D) ∧ (h0 v D:ℝ) ≤
      max (2+(sqD (projection D):ℝ)/2) (max (1+L/3) (1+3*S)) := by
  obtain ⟨b,t,n⟩ := section_bound s i h
  refine ⟨b,?_⟩
  rcases b.eq_or_lt with q|q
  · rcases eq_or_ne D 0 with rfl|z
    · apply le_max_of_le_left
      rw [h0_zero,← q]
      norm_num
    have e := s h z
    have r : pair (projection D) X = pair D X := by
      rw [show projection D=D+Kdot D • canonical from rfl,pair_add,pair_scale,
        commute canonical,← Kdot,a.orth,mul_zero,add_zero]
    apply le_max_of_le_right
    rcases (e.pairing a.toNull.future).eq_or_lt with c|c
    · apply le_max_of_le_left
      obtain ⟨j,k,d⟩ := a.coordinate e ((commute X _).trans c.symm)
      obtain ⟨l,m⟩ := a.primitive
      have f : l (projection D)=j := by rw [d,map_zsmul,zsmul_eq_mul,m,mul_one,Int.cast_id]
      have o := n q.symm l (by rw [f];exact k)
      have p : pair D Y = j*9 := by
        have x := congrArg (fun v => pair v Y) d
        change pair (D+Kdot D • canonical) Y = pair _ Y at x
        rwa [pair_add,pair_scale,pair_scale,g,commute canonical,← Kdot,y,mul_zero,add_zero] at x
      rw [f] at o
      rw [p,Int.cast_mul,Int.cast_ofNat] at w
      have l' : (h0 v D:ℝ) ≤ 1+(j:ℝ) := by exact_mod_cast o
      linarith only [l',w]
    · apply le_max_of_le_right
      have p := n q.symm (against X) c
      change _ ≤ 1+pair (projection D) X at p
      rw [r] at p
      have l : (h0 v D:ℝ) ≤ 1+(pair D X:ℝ) := by exact_mod_cast p
      linarith only [l,u]
  apply le_max_of_le_left
  have f : 2*(h0 v D:ℝ) ≤ (sqD (projection D):ℝ)+4 := by exact_mod_cast t q
  linarith only [f]
end

section
/-! Both estimates in the coordinates of the residual divisors. -/
open TwoWeights TwoWeights.Applications
open EPI.Elliptic SmoothingWithArcs Cusp FastCurve
open EPI.Mixed.Effective
variable [IsAlgClosed K] {x : Site} {f : ℝ} {P : Powers} {z : ℚ}

/-- Bounds for both residual divisor classes. -/
theorem residuals (s : SurfaceTest v) (t : LatticeData D P z x f)
    {Q : Div} (a : Q = EPI.Mixed.residual D P-fast ∨ Q = EPI.Mixed.residual D P-Cusp.slow)
    (h : EPI.Incidence.Coble.Effective v Q) :
    0 ≤ sqD (projection Q) ∧ (h0 v Q:ℝ) ≤
      max (2+(sqD (projection Q):ℝ)/2) (max (1+x.ell/3) (1+3*x.s)) := by
  refine lemma_C_4 s.strict s.marks Cusp.primitive axes_null.2 axes_null.1.orth ?_ ?_ h
  · rcases a with rfl|rfl <;> rw [sub_eq_add_neg,pair_add,pair_neg]
    · rw [axis_numbers.1]
      push_cast
      linarith only [t.coordinates.1]
    · rw [axis_numbers.2.1]
      push_cast
      linarith only [t.coordinates.1]
  · rcases a with rfl|rfl <;> rw [sub_eq_add_neg,pair_add,pair_neg]
    · rw [axis_numbers.2.2.1]
      push_cast
      linarith only [t.coordinates.2]
    · rw [axis_numbers.2.2.2]
      push_cast
      linarith only [t.coordinates.2]

theorem fast_slow (s : SurfaceTest v) (t : LatticeData D P z x f) :
    x.Moving (h0 v (EPI.Mixed.residual D P-fast):ℝ) (x.fastSquare f (euler D)) ∧
    x.Moving (h0 v (EPI.Mixed.residual D P-Cusp.slow):ℝ) (x.slowSquare f (euler D)/2) := by
  constructor
  · intro p
    obtain ⟨r,w⟩ := residuals s t (Or.inl rfl) (h0_positive.mp (by exact_mod_cast p))
    rw [← t.fast_projection]
    exact ⟨by positivity,w⟩
  · intro p
    obtain ⟨r,w⟩ := residuals s t (Or.inr rfl) (h0_positive.mp (by exact_mod_cast p))
    rw [← t.slow_projection]
    exact ⟨by positivity,w⟩
end

end
end EPI.Mixed.Moving
