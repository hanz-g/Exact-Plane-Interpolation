import EPIPaperICommonMovingAnyPrime093

/-! Removing connected components with one unit of extra cost, including self-intersection zero. -/

namespace EPI.Mixed.Moving
noncomputable section
set_option autoImplicit false
open Finset Module EPI.Incidence.Coble EPI.Incidence.Marked
open EPI.PolynomialJet EPIOneMarkedRees EPI.Leading BiranII
open EPI.Incidence.Coble renaming norm → sqD
variable {K : Type*} [Field K] {v : Ten → K × K} {D A B C X Y : Div}

section
/-! Restrict component by component, paying the extra unit only at the first cut. -/
def Nef (v : Ten → K × K) (D : Div) : Prop :=
  ∀ ⦃R⦄, Effective v R → 0 ≤ pair D R

variable [IsAlgClosed K]

/-- After the first prime, discard components meeting the portion already
removed. Each new restriction then costs at most the intersection with D.
Only a remainder orthogonal to its complement can survive. -/
theorem peel (s : StrictBound v) (i : Function.Injective v) (n : Nef v D)
    (h : Effective v A) (e : Effective v (D-A)) (z : D-A ≠ 0) :
    ∃ R, Effective v R ∧ Effective v (D-R) ∧ D-R ≠ 0 ∧ pair (D-R) R ≤ 0 ∧
      (h0 v A:ℤ) ≤ h0 v R + pair D A - pair D R := by
  generalize g : (projection A).1.toNat = a
  induction a using Nat.strong_induction_on generalizing A with
  | ind a ih =>
    rcases le_or_gt (pair (D-A) A) 0 with y|y
    · exact ⟨A,h,e,z,y,by omega⟩
    obtain ⟨C,c,hc,p⟩ := find_positive h y
    have u : D-(A-C) = C+(D-A) := by abel
    have e' : Effective v (D-(A-C)) := by rw [u];exact c.effective.add e
    have z' : D-(A-C) ≠ 0 := by rw [u];exact neq_sum s c.effective e z
    obtain ⟨R,k,l,w,t,b⟩ := ih _ (g ▸ rest s c hc) hc e' z' rfl
    have r := restrict c i A
    have j := n c.effective
    rw [sub_eq_add_neg,pair_add,pair_neg] at p
    rw [sub_eq_add_neg A C,add_pair,neg_pair,← sub_eq_add_neg A C] at b
    refine ⟨R,k,l,w,t,?_⟩
    omega

theorem first (s : StrictBound v) (i : Function.Injective v) (n : Nef v D)
    (h : Effective v D) (d : D ≠ 0) :
    ∃ R, Effective v R ∧ Effective v (D-R) ∧ D-R ≠ 0 ∧ pair (D-R) R ≤ 0 ∧
      (h0 v D:ℤ) ≤ h0 v R + sqD D + 1 := by
  obtain ⟨C,A,c,e,r⟩ := h.component_or_zero.resolve_left d
  have w : D-A=C := by rw [r,add_sub_cancel_right]
  obtain ⟨R,k,l,z,p,b⟩ := peel s i n e (w.symm ▸ c.effective) (w.symm ▸ c.nonzero)
  have u := restrict c i D
  rw [show D-C=A by rw [r,add_sub_cancel_left]] at u
  have t : sqD D = pair D C + pair D A := by rw [← add_pair,← r];rfl
  have j := n c.effective
  have m := n k
  exact ⟨R,k,l,z,p,by omega⟩
end

section
/-! A nonpositive cut of a nef class lies on a single null ray. -/
theorem original_future (h : Effective v A) (a : A ≠ 0)
    (z : 0 ≤ sqD A) : Future A :=
  ⟨h.1.lt_of_ne (fun b => a (degree_zero b.symm z)),z⟩

/-- A nonpositive cut of a nef divisor is necessarily a union of
proportional square-zero classes. -/
theorem null_cut (n : Nef v D) (h : Effective v A) (a : A ≠ 0)
    (e : Effective v (D-A)) (b : D-A ≠ 0) (t : pair (D-A) A ≤ 0) :
    Future A ∧ Future (D-A) ∧ sqD A = 0 ∧ sqD D = 0 ∧
    (D-A).1 • A = A.1 • (D-A) := by
  have r := n h
  have u := n e
  have j : pair D A = pair (D-A) A + sqD A := by
    rw [sub_eq_add_neg,pair_add,pair_neg,← EPI.Incidence.Coble.norm]
    omega
  have l : pair D (D-A) = sqD (D-A) + pair (D-A) A := by
    unfold EPI.Incidence.Coble.norm
    rw [← add_pair,sub_add_cancel,commute]
  have p := original_future h a (by omega)
  have q := original_future e b (by omega)
  have f := le_antisymm t (q.pairing p)
  have w := q.proportional p f
  have y := congrArg (fun x => pair x A) w
  change pair _ _ = pair _ _ at y
  rw [pair_scale,pair_scale,f,mul_zero,← EPI.Incidence.Coble.norm] at y
  have z := (mul_eq_zero.mp y).resolve_left q.1.ne'
  have y' := congrArg (fun x => pair (D-A) x) w
  change pair _ _ = pair _ _ at y'
  rw [scale_pair,scale_pair,f,mul_zero,← EPI.Incidence.Coble.norm] at y'
  have z' := (mul_eq_zero.mp y'.symm).resolve_left p.1.ne'
  refine ⟨p,q,z,?_,w⟩
  have m := norm_add (D-A) A
  rw [sub_add_cancel] at m
  omega

theorem smaller_k (n : Nef v D) (h : Effective v A) (a : A ≠ 0)
    (e : Effective v (D-A)) (b : D-A ≠ 0) (t : pair (D-A) A ≤ 0)
    (k : Kdot D ≠ 0) :
    Kdot A ≠ 0 ∧ |Kdot A| < |Kdot D| ∧ Nef v A := by
  obtain ⟨x,y,_,_,m⟩ := null_cut n h a e b t
  have q : D.1 • A = A.1 • D := by
    rw [Prod.fst_sub,sub_smul,smul_sub] at m
    exact sub_left_inj.mp m
  have w := congrArg Kdot q
  unfold Kdot at w
  rw [pair_scale,pair_scale] at w
  have g := x.1
  have l : A.1 < D.1 := sub_pos.mp y.1
  have d := g.trans l
  refine ⟨?_,?_,?_⟩
  · change D.1 * Kdot A = A.1 * Kdot D at w
    exact right_ne_zero_of_mul (w.symm ▸ mul_ne_zero g.ne' k)
  · change D.1 * Kdot A = A.1 * Kdot D at w
    have u := congrArg abs w
    rw [abs_mul,abs_mul,abs_of_pos d,abs_of_pos g] at u
    exact lt_of_mul_lt_mul_left (u.trans_lt (mul_lt_mul_of_pos_right l (abs_pos.mpr k))) d.le
  intro X z
  have v := congrArg (fun r => pair r X) q
  change pair _ _ = pair _ _ at v
  rw [pair_scale,pair_scale] at v
  exact nonneg_of_mul_nonneg_right (v.symm ▸ mul_nonneg g.le (n z)) d
end

section
/-! Dimension bounds for small or zero self-intersection without a pencil hypothesis. -/
variable [IsAlgClosed K]

/-- Elementary substitute for a general irreducible member. -/
theorem big_system (s : StrictBound v) (i : Function.Injective v)
    (h : Effective v D) (n : Nef v D) (q : 0 < sqD D) :
    (h0 v D:ℤ) ≤ sqD D + 2 := by
  have d : D ≠ 0 := by rintro rfl; simp [EPI.Incidence.Coble.norm,pair] at q
  obtain ⟨R,a,b,c,t,m⟩ := first s i n h d
  have w : R = 0 := by
    by_contra u
    exact q.ne' (null_cut n a u b c t).2.2.2.1
  rw [w,h0_zero] at m
  omega

/-- Along a nef null ray with nonzero canonical degree each new
independent section costs at least one unit of absolute canonical degree. -/
theorem null_system (s : StrictBound v) (i : Function.Injective v)
    (h : Effective v D) (n : Nef v D) (q : sqD D = 0) (k : Kdot D ≠ 0) :
    (h0 v D:ℤ) ≤ |Kdot D| + 1 := by
  generalize m : |Kdot D|.toNat = d
  induction d using Nat.strong_induction_on generalizing D with
  | ind d ih =>
    have p : D ≠ 0 := by rintro rfl; simp [Kdot,pair] at k
    obtain ⟨A,a,b,c,t,w⟩ := first s i n h p
    rcases eq_or_ne A 0 with r|r
    · rw [r,h0_zero] at w
      have := abs_pos.mpr k
      omega
    obtain ⟨u,z,y⟩ := smaller_k n a r b c t k
    have f := (null_cut n a r b c t).2.2.1
    have := abs_nonneg (Kdot A)
    have := ih |Kdot A|.toNat (by omega) a y f u rfl
    omega

theorem small_square (s : StrictBound v) (i : Function.Injective v)
    (h : Effective v D) (n : Nef v D) (u : 0 < sqD (projection D))
    (q : sqD D ≤ (Kdot D)^2) :
    2*(h0 v D:ℤ) ≤ sqD (projection D)+4 := by
  rw [projected_square] at u ⊢
  rcases (n h).eq_or_lt with x|x
  · change 0 = sqD D at x
    have k : Kdot D ≠ 0 := by intro y;rw [y,← x] at u;norm_num at u
    have r := null_system s i h n x.symm k
    linarith only [r,x,sq_nonneg (|Kdot D|-1),sq_abs (Kdot D)]
  have := big_system s i h n x
  omega
end

end
end EPI.Mixed.Moving
