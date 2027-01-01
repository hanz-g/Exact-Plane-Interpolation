import EPIPaperICommonMovingSmallObstruction093
import EPIPaperICommonMovingNullAndFixed093

/-! Upper bound for all effective classes of positive projected square. -/

namespace EPI.Mixed.Moving
noncomputable section
set_option autoImplicit false
open Finset Module EPI.Incidence.Coble EPI.Incidence.Marked
open EPI.PolynomialJet EPIOneMarkedRees EPI.Leading BiranII
open EPI.Incidence.Coble renaming norm → sqD
variable {K : Type*} [Field K] {v : Ten → K × K} {D A B C X Y : Div}

section
/-! Projection inequalities inherited by each prime component of the obstruction. -/
/-- The projection of A lies strictly before the halfway point in
the sense that the difference after doubling A is still future. -/
def Half (D A : Div) := Future (projection D - (projection A + projection A))

theorem Half.bounds (w : Half D A) (a : Future (projection A))
    (b : Future (projection D)) :
    2*sqD (projection A) ≤ pair (projection D) (projection A) ∧
    2*pair (projection D) (projection A) ≤ sqD (projection D) := by
  unfold Half at w
  have x := w.pairing a
  have y := b.pairing w
  rw [sub_eq_add_neg,pair_add,pair_neg,pair_add] at x
  rw [sub_eq_add_neg,add_pair,neg_pair,add_pair] at y
  unfold EPI.Incidence.Coble.norm
  constructor <;> omega

theorem Half.inherit (w : Half D A) (s : StrictBound v) (e : Effective v (A-B)) :
    Half D B := by
  rcases eq_or_ne (A-B) 0 with z|z
  · rw [← sub_eq_zero.mp z]
    exact w
  have p := s e z
  have y : projection D-(projection B+projection B) =
      (projection D-(projection A+projection A))+
      (projection (A-B)+projection (A-B)) := by rw [proj_sub];abel
  rw [Half,y]
  exact Future.add w (p.add p)

theorem Half.timelike (w : Half D A) (a : Future (projection A))
    (u : 0 < sqD (projection D)) :
    0 < sqD (projection (D-A)) := by
  let L := projection D-(projection A+projection A)
  have t : Future L := w
  have y := t.pairing a
  have z := norm_add L (projection A+projection A)
  have d := norm_add L (projection A)
  have g : L+(projection A+projection A) = projection D := sub_add_cancel _ _
  have h : L+projection A = projection (D-A) := by unfold L;rw [proj_sub];abel
  rw [g,norm_add,add_pair,← EPI.Incidence.Coble.norm] at z
  rw [h] at d
  have := t.2
  have := a.2
  omega

theorem pos_pair (a : Future A) (b : Future B) (s : 0 < sqD A) : 0 < pair A B := by
  refine (a.pairing b).lt_of_ne ?_
  intro t
  have h := a.proportional b t.symm
  have y := congrArg (fun v => pair A v) h
  change pair _ _ = pair _ _ at y
  rw [scale_pair,scale_pair,t.symm,mul_zero,← EPI.Incidence.Coble.norm] at y
  exact (mul_pos b.1 s).ne y
end

section
/-! An obstructing component pays for one complete restriction with room for the induction. -/
variable [IsAlgClosed K]

/-- A section surplus forces positive canonical degree, and supplies a prime
whose restriction costs less than the decrease of the projected bound. -/
theorem light_prime (s : StrictBound v) (i : Function.Injective v) (h : Effective v D)
    (n : Nef v D) (u : 0 < sqD (projection D)) (q : (Kdot D)^2 < sqD D)
    (bad : ¬ Upper v D) :
    0 < Kdot D ∧ ∃ A, Component v A ∧ Half D A ∧ pair D A < Kdot A := by
  have l : Nonnegative D := by
    refine ⟨h.1,fun i => ?_⟩
    rw [← exceptional_pair]
    exact n (Effective.exceptional v _)
  obtain ⟨R,r,y,z,p⟩ := raw_obstruction i l q (lt_of_not_ge bad)
  obtain ⟨a,b⟩ := adjoint_size q
  have t := negative_intersection a (fun w => (b w).1) y z p
  have g : Half D R := by
    have c := cone_proj (double_residual a z p)
    rw [proj_sub,proj_sub,project_add,
      show projection canonical = 0 by
        change canonical+Kdot canonical • canonical=0
        rw [show Kdot canonical = -1 from canonical_square,neg_one_smul,add_neg_cancel],
      sub_zero] at c
    exact c
  have x := s r (by intro j; rw [j] at y; exact lt_irrefl _ y)
  have d := s h (by rintro rfl; simp [EPI.Incidence.Coble.norm,pair] at u)
  obtain ⟨A,j,e,w⟩ := find_negative r t
  rw [sub_eq_add_neg,pair_add,pair_neg,commute canonical,← Kdot] at t p w
  refine ⟨?_,A,j,g.inherit s e,by omega⟩
  have k : 0 < Kdot R := by have := n r;omega
  have pm := (g.bounds x d).1
  have pn := pos_pair d x u
  rw [proj_pair] at pm pn
  rw [projected_square] at pm
  have c : 0 ≤ Kdot R * (Kdot R-1) := mul_nonneg k.le (by omega)
  by_contra! o
  linarith only [pm,pn,p,c,mul_nonpos_of_nonpos_of_nonneg o k.le]

theorem pay (k : 0 < Kdot D) (p : pair D A < Kdot A) (z : 0 ≤ pair D A)
    (w : Half D A) (a : Future (projection A)) (d : Future (projection D)) :
    2*(pair D A+1)+sqD (projection (D-A)) ≤ sqD (projection D) ∧
    2*pair D A ≤ sqD (projection D) := by
  obtain ⟨r,y⟩ := w.bounds a d
  rw [proj_sub,norm_sub]
  rw [proj_pair] at r y ⊢
  have c : Kdot A ≤ Kdot D*Kdot A := le_mul_of_one_le_left (by omega) k
  exact ⟨by omega,by omega⟩
end

section
/-! A bound for every effective signed class using only strictness of the projection and distinct markings. -/
variable [IsAlgClosed K]

/-- The section bound for every effective class of positive projected square
on a marking with no nonzero effective class of zero projection. -/
theorem projected (s : StrictBound v) (i : Function.Injective v)
    (h : Effective v D) (u : 0 < sqD (projection D)) :
    2*(h0 v D:ℤ) ≤ sqD (projection D)+4 := by
  change Upper v D
  generalize g : (projection D).1.toNat = n
  induction n using Nat.strong_induction_on generalizing D with
  | ind n ih =>
    have step (Y : Div) (l : (projection Y).1.toNat < (projection D).1.toNat)
        (m : Effective v Y) (a : 0 < sqD (projection Y)) : Upper v Y :=
      ih _ (g ▸ l) m a rfl
    by_cases w : Nef v D
    · rcases le_or_gt (sqD D) ((Kdot D)^2) with q|q
      · exact small_square s i h w u q
      by_contra bad
      obtain ⟨k,A,a,b,p⟩ := light_prime s i h w u q bad
      have d := s h (by rintro rfl; simp [EPI.Incidence.Coble.norm,pair] at u)
      have r := w a.effective
      obtain ⟨c,t⟩ := pay k p r b (s.component a) d
      have y := restrict a i D
      apply bad
      unfold Upper
      rcases eq_or_ne (h0 v (D-A)) 0 with z|z
      · omega
      have e := h0_positive.mp (Nat.pos_of_ne_zero z)
      have j := step _ (rest s a e) e (b.timelike (s.component a) u)
      unfold Upper at j
      omega
    exact fixed_cut s i h u w step

theorem section_bound (s : StrictBound v) (i : Function.Injective v)
    (h : Effective v D) :
    0 ≤ sqD (projection D) ∧
    (0 < sqD (projection D) → 2*(h0 v D:ℤ) ≤ sqD (projection D)+4) ∧
    (sqD (projection D) = 0 → ∀ l : Div →+ ℤ, 0 < l (projection D) →
      (h0 v D:ℤ) ≤ 1+l (projection D)) :=
  ⟨nonnegative s h,projected s i h,fun z l => null_projection s i h z l⟩
end

end
end EPI.Mixed.Moving
