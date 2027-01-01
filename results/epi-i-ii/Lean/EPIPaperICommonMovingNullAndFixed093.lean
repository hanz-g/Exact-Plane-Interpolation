import EPIPaperICommonMovingPeeling093

/-! Integral coordinates on a null ray and reduction by fixed parts. -/

namespace EPI.Mixed.Moving
noncomputable section
set_option autoImplicit false
open Finset Module EPI.Incidence.Coble EPI.Incidence.Marked
open EPI.PolynomialJet EPIOneMarkedRees EPI.Leading BiranII
open EPI.Incidence.Coble renaming norm → sqD
variable {K : Type*} [Field K] {v : Ten → K × K} {D A B C X Y : Div}

section
/-! Orthogonal projections on the same null ray carry positive integral coordinates. -/
theorem proj_pair (A B : Div) :
    pair (projection A) (projection B) = pair A B + Kdot A * Kdot B := by
  rw [show projection B = B+Kdot B • canonical from rfl,add_pair,scale_pair,← Kdot,orthogonal,mul_zero,add_zero,
    projection,pair_add,pair_scale,commute canonical,← Kdot]

theorem proj_sub (A B : Div) : projection (A-B)=projection A-projection B := by
  exact eq_sub_of_add_eq (by rw [← project_add,sub_add_cancel])

theorem nonnegative (s : StrictBound v) (e : Effective v A) :
    0 ≤ sqD (projection A) := (projected_square A).symm ▸ s.toBound.squared e

theorem pt (s : StrictBound v) (a : Effective v A) (b : Effective v B) :
    0 ≤ pair (projection A) (projection B) := by
  rcases eq_or_ne A 0 with rfl|x
  · simp [pair]
  rcases eq_or_ne B 0 with rfl|y
  · simp [pair]
  exact (s a x).pairing (s b y)

theorem nonpositive_piece (h : Effective v D) (z : D ≠ 0) (q : sqD D ≤ 0) :
    ∃ A, Component v A ∧ Effective v (D-A) ∧ pair D A ≤ 0 := by
  obtain ⟨R,X,r,e,u⟩ := h.component_or_zero.resolve_left z
  rcases le_or_gt (pair D R) 0 with l|l
  · exact ⟨R,r,by rw [u,add_sub_cancel_left];exact e,l⟩
  have j : pair D R + pair D X = sqD D := by rw [← add_pair,← u];rfl
  obtain ⟨A,a,w,y⟩ := find_negative (D:=D) e (by omega)
  exact ⟨A,a,by rw [u,add_sub_assoc];exact r.effective.add w,y.le⟩

theorem same_ray (s : StrictBound v)
    (q : sqD (projection D)=0) (a : Effective v A) (b : Effective v (D-A)) :
    sqD (projection A)=0 ∧ pair (projection D) (projection A)=0 := by
  have t := norm_add (projection (D-A)) (projection A)
  rw [← project_add,sub_add_cancel] at t
  have r := pt s b a
  have := nonnegative s a
  have := nonnegative s b
  have u : pair (projection D) (projection A)=
      pair (projection (D-A)) (projection A)+sqD (projection A) := by
    rw [proj_sub,sub_eq_add_neg,pair_add,pair_neg,← EPI.Incidence.Coble.norm]
    omega
  exact ⟨by omega,by omega⟩

theorem positive_coordinate (s : StrictBound v) (h : Effective v D)
    (q : sqD (projection D)=0) (a : Effective v A) (b : Effective v (D-A))
    (w : A ≠ 0) {l : Div →+ ℤ} (g : 0 < l (projection D)) :
    0 < l (projection A) := by
  have y : D ≠ 0 := by rintro rfl; simp at g
  have z := (s h y).proportional (s a w) (same_ray s q a b).2
  have e := congrArg l z
  rw [map_zsmul,map_zsmul,zsmul_eq_mul,zsmul_eq_mul] at e
  exact pos_of_mul_pos_right (e.symm ▸ mul_pos (s a w).1 g) (s h y).1.le
end

section
/-! Sections in an integral coordinate on a primitive null ray. -/
variable [IsAlgClosed K]

/-- A null projection controls the section count in every positive
integral coordinate, even when the original class has fixed components. -/
theorem null_projection (s : StrictBound v) (i : Function.Injective v)
    (h : Effective v D) (q : sqD (projection D)=0) (l : Div →+ ℤ)
    (p : 0 < l (projection D)) :
    (h0 v D:ℤ) ≤ 1+l (projection D) := by
  generalize g : (projection D).1.toNat = n
  induction n using Nat.strong_induction_on generalizing D with
  | ind n ih =>
    have z : D ≠ 0 := by rintro rfl; simp at p
    have w : sqD D ≤ 0 := by rw [projected_square] at q;have := sq_nonneg (Kdot D);omega
    obtain ⟨A,c,b,t⟩ := nonpositive_piece h z w
    have k := restrict c i D
    have u := positive_coordinate s h q c.effective b c.nonzero p
    have a : Effective v (D-(D-A)) := by rw [sub_sub_cancel];exact c.effective
    have cost := congrArg l (project_add (D-A) A)
    rw [sub_add_cancel,map_add] at cost
    rcases eq_or_ne (D-A) 0 with y|y
    · rw [y,h0_zero] at k
      omega
    have j := positive_coordinate s h q b a y p
    have v := (same_ray s q b a).1
    have := ih _ (g ▸ rest s c b) b v j rfl
    omega

def against (B : Div) : Div →+ ℤ where
  toFun A := pair A B
  map_zero' := by simp [pair]
  map_add' A D := pair_add A D B

theorem cross_positive (X Y : Div) (z : 0 < sqD (X+Y))
    (q : sqD Y=0) (y : Future Y) (x : Future X) :
    0 < pair Y X := by
  rw [norm_add] at z
  refine (y.pairing x).lt_of_ne fun b => ?_
  have e := y.proportional x b.symm
  have t := congrArg (fun v => pair v X) e
  change pair _ _ = pair _ _ at t
  rw [pair_scale,pair_scale,b.symm,mul_zero,← EPI.Incidence.Coble.norm] at t
  have k := (mul_eq_zero.mp t).resolve_left y.1.ne'
  rw [commute X] at z
  omega
end

section
/-! Negative intersections drop the measure and preserve the bound, including a null remainder. -/
variable [IsAlgClosed K]

def Upper (v : Ten → K × K) (D : Div) :=
  2*(h0 v D:ℤ) ≤ sqD (projection D)+4

theorem fixed_cut (s : StrictBound v) (i : Function.Injective v)
    (h : Effective v D) (q : 0 < sqD (projection D)) (n : ¬ Nef v D)
    (ih : ∀ R, (projection R).1.toNat < (projection D).1.toNat →
      Effective v R → 0 < sqD (projection R) → Upper v R) : Upper v D := by
  unfold Nef at n
  push Not at n
  obtain ⟨B,e,p⟩ := n
  obtain ⟨A,a,_,t⟩ := find_negative e p
  have c := a.fixed i t
  have r : Effective v (D-A) := h0_positive.mp (c ▸ h0_positive.mpr h)
  have f := s.component a
  have y := norm_add (projection A) (projection (D-A))
  have b : projection A+projection (D-A) = projection D := by
    rw [← project_add,add_sub_cancel]
  rw [b] at y
  have u := pt s a.effective r
  have j := f.2
  unfold Upper
  rw [c]
  rcases eq_or_ne (D-A) 0 with z|z
  · rw [z,h0_zero];omega
  rcases (nonnegative s r).eq_or_lt with w|w
  · have x := cross_positive _ _ (by rwa [b]) w.symm (s r z) f
    have l := null_projection s i r w.symm (against (projection A)) x
    change _ ≤ 1+pair (projection (D-A)) (projection A) at l
    rw [commute (projection (D-A))] at l
    omega
  have k := ih _ (rest s a r) r w
  unfold Upper at k
  omega
end

end
end EPI.Mixed.Moving
