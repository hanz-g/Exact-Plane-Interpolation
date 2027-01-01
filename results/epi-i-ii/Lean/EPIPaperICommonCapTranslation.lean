import EPIMixedTranslateRay

/-! An integral translation at a null ray for both angular caps -/

namespace EPI.Mixed
noncomputable section
set_option autoImplicit false
open EPI.Incidence.Coble EPI.Incidence.Marked TwoWeights Cusp FastCurve
open EPI.Incidence.Coble.Torsion
variable {K : Type*} [Field K] {v : Ten → K × K} {Q R X Y : Div}


section
/-! Bound every positive canonical intersection by the square root plus one over the integers -/
/-- The only use of the classification of positive null primes. -/
def NullOne (v : Ten → K × K) :=
  ∀ ⦃R⦄, Component v R → 0 < Kdot R → EPI.Incidence.Coble.norm (projection R)=0 → Kdot R=1

theorem null_one [IsAlgClosed K] {L S : Type*} [Field L] [CharZero L]
    [IsAlgClosed L] [CommRing S] {p : Place S L K} {e : FieldOfDefinition →+* L}
    (m : MarkedPair p (site (point e)) v) (j : StrictBound v) : NullOne v :=
  fun _ c k t => (c.null_prime m j k t).2.1

theorem SurfaceTest.axis (s : SurfaceTest v) (q : Component v R) (z : 0 < Kdot R) :
    1 ≤ pair ray (projection R) := by
  have y := s.strict.component q
  have k : 0 < pair ray (projection R) := by
    refine (Cusp.primitive.toNull.future.pairing y).lt_of_ne ?_
    intro p
    obtain ⟨j,u,r⟩ := Cusp.primitive.coordinate y p.symm
    rw [← Int.toNat_of_nonneg u.le,natCast_zsmul] at r
    exact z.not_ge (s.exclude q r)
  omega

theorem SurfaceTest.adjunction [IsAlgClosed K] (s : SurfaceTest v)
    (n : NullOne v) (q : Component v R) (k : 0 < Kdot R) :
    (Kdot R-1)^2 ≤ EPI.Incidence.Coble.norm (projection R) := by
  have g := (s.strict.component q).2
  rcases lt_or_ge (Kdot R) 3 with a|a
  · rcases g.eq_or_lt with h|h
    · rw [n q k h.symm]
      simpa using g
    have l : Kdot R=1 ∨ Kdot R=2 := by omega
    rcases l with t|t <;> rw [t] <;> norm_num <;> omega
  rw [projected_square]
  linarith only [a,q.adjunction s.marks]

theorem translated_pair {a k : ℤ} (h : Future X) (u : a^2 < EPI.Incidence.Coble.norm X)
    (w : Future Y) (d : (k-1)^2 ≤ EPI.Incidence.Coble.norm Y) : a*(k-1) < pair X Y := by
  have t := (sq_nonneg a).trans_lt u
  have m := hits h t w
  rcases w.2.eq_or_lt with r|r
  · have : k-1=0 := by nlinarith only [d,r]
    simpa only [this,mul_zero] using m
  have y := reverse_cauchy h t Y
  have c : (a*(k-1))^2 < (pair X Y)^2 := by
    rw [mul_pow]
    exact lt_of_lt_of_le
      ((mul_le_mul_of_nonneg_left d (sq_nonneg a)).trans_lt
        (mul_lt_mul_of_pos_right u r)) y
  nlinarith only [m,c]
end

section
/-! Move the projection exactly by the canonical coefficient and apply reverse Cauchy once -/
def shift (Q : Div) := projection Q - (Kdot Q+1) • ray

theorem shift_square (Q : Div) :
    EPI.Incidence.Coble.norm (shift Q)=EPI.Incidence.Coble.norm (projection Q)-2*(Kdot Q+1)*pair Q ray := by
  have t : pair (projection Q) ray = pair Q ray := by
    have y : pair canonical ray = 0 := (commute _ _).trans Cusp.primitive.toNull.orth
    rw [projection,pair_add,pair_scale,y,mul_zero,add_zero]
  rw [shift,sub_eq_add_neg,norm_add,EPI.Incidence.Coble.norm_neg,norm_scale,Cusp.primitive.square,
    neg_pair,scale_pair,t]
  ring

theorem adjoint_square (Q : Div) :
    EPI.Incidence.Coble.norm (Q-canonical)=EPI.Incidence.Coble.norm (projection Q)-(Kdot Q+1)^2 := by
  rw [projected_square,sub_eq_add_neg,norm_add,EPI.Incidence.Coble.norm_neg,neg_pair,
    show EPI.Incidence.Coble.norm canonical=-1 from canonical_square,Kdot]
  ring

theorem shift_pair (Q R : Div) :
    pair (Q-canonical) R = pair (shift Q) (projection R) +
      (Kdot Q+1)*(pair ray (projection R)-Kdot R) := by
  rw [adjoint_pair,shift,sub_eq_add_neg (projection Q),pair_add,pair_neg,pair_scale]
  ring

theorem SurfaceTest.shift_positive [IsAlgClosed K] (s : SurfaceTest v) (n : NullOne v)
    (e : 0 ≤ Kdot Q+1) (t : 0 < (shift Q).1) (u : (Kdot Q+1)^2 < EPI.Incidence.Coble.norm (shift Q))
    (q : Component v R) : 0 < pair (Q-canonical) R := by
  have y := s.strict.component q
  have l := (sq_nonneg _).trans_lt u
  have h : Future (shift Q) := ⟨t,l.le⟩
  rw [shift_pair]
  rcases lt_or_ge 0 (Kdot R) with k|k
  · have x := translated_pair h u y (s.adjunction n q k)
    linarith only [x,mul_le_mul_of_nonneg_left (s.axis q k) e]
  exact add_pos_of_pos_of_nonneg (hits h l y)
    (mul_nonneg e (sub_nonneg.mpr (k.trans (Cusp.primitive.toNull.future.pairing y))))

theorem SurfaceTest.shift_test [IsAlgClosed K] (s : SurfaceTest v) (n : NullOne v)
    (e : 0 ≤ Kdot Q+1) (t : 0 < (shift Q).1) (u : (Kdot Q+1)^2 < EPI.Incidence.Coble.norm (shift Q)) :
    NonnegativeIntersections v (Q-canonical) := by
  intro R r
  exact r.induction (P:=fun A => 0 ≤ pair (Q-canonical) A)
    (by simp [pair]) (fun _ g => (s.shift_positive n e t u g).le)
    (fun _ _ i j => by rw [add_pair]; exact add_nonneg i j)
end

section
/-! Move by precisely the coefficient, then recover surjectivity of the jet evaluation -/
theorem SurfaceTest.axis_nonnegative (s : SurfaceTest v)
    (h : EPI.Incidence.Coble.Effective v Q) : 0 ≤ pair Q ray := by
  have p : pair (projection Q) ray = pair Q ray := by
    have t : pair canonical ray = 0 := (commute _ _).trans Cusp.primitive.orth
    rw [projection,pair_add,pair_scale,t,mul_zero,add_zero]
  by_cases u : Q=0
  · simp [u,pair]
  rw [← p]
  exact (s.strict h u).pairing Cusp.primitive.toNull.future

theorem shift_big (e : 0 ≤ Kdot Q+1) (t : 0 < (shift Q).1)
    (u : (Kdot Q+1)^2 < EPI.Incidence.Coble.norm (shift Q)) : 0 < EPI.Incidence.Coble.norm (Q-canonical) := by
  have h : Future (shift Q) := ⟨t,le_trans (sq_nonneg _) u.le⟩
  have y := h.pairing Cusp.primitive.toNull.future
  have a : pair ray ray = 0 := Cusp.primitive.square
  rw [shift,sub_eq_add_neg,pair_add,pair_neg,pair_scale,a,
    mul_zero,neg_zero,add_zero,projection,pair_add,pair_scale,
    commute canonical ray,← Kdot,Cusp.primitive.orth,mul_zero,add_zero] at y
  rw [adjoint_square,sub_pos]
  rw [shift_square] at u
  linarith only [u,mul_nonneg (mul_nonneg (show (0:ℤ) ≤ 2 by decide) e) y]

theorem SurfaceTest.shift_sections [IsAlgClosed K] (s : SurfaceTest v) (n : NullOne v)
    (q : Nonnegative Q) (e : 0 ≤ Kdot Q+1)
    (t : 0 < (shift Q).1) (u : (Kdot Q+1)^2 < EPI.Incidence.Coble.norm (shift Q)) :
    (Module.finrank K (sections v Q):ℤ) = euler Q :=
  adjoint_sections s.marks q (shift_big e t u) (s.shift_test n e t u)
end

end
end EPI.Mixed
