import EPIPaperICommonCapTranslation

/-! Translate the projection by the absolute value of either canonical coefficient. -/

namespace EPI.Mixed
noncomputable section
set_option autoImplicit false
open EPI.Incidence.Coble EPI.Incidence.Marked TwoWeights Cusp FastCurve
open EPI.Incidence.Coble.Torsion
variable {K : Type*} [Field K] {v : Ten → K × K} {Q R X Y : Div} {h : ℤ}


section
/-! For negative canonical coefficient use its absolute value in the null translation. -/
def translateBy (Q : Div) (h : ℤ) := projection Q - h • ray

theorem projection_ray (Q : Div) : pair (projection Q) ray = pair Q ray := by
  have y : pair canonical ray = 0 := (commute _ _).trans Cusp.primitive.orth
  rw [projection,pair_add,pair_scale,y,mul_zero,add_zero]

theorem translate_square (Q : Div) (h : ℤ) :
    EPI.Incidence.Coble.norm (translateBy Q h) = EPI.Incidence.Coble.norm (projection Q)-2*h*pair Q ray := by
  rw [translateBy,sub_eq_add_neg,norm_add,EPI.Incidence.Coble.norm_neg,norm_scale,
    Cusp.primitive.square,neg_pair,scale_pair,projection_ray]
  ring

theorem negative_pair (c : Kdot Q+1 = -h) (R : Div) :
    pair (Q-canonical) R =
      pair (translateBy Q h) (projection R) + h*(pair ray (projection R)+Kdot R) := by
  rw [adjoint_pair,c,translateBy,sub_eq_add_neg (projection Q),pair_add,pair_neg,pair_scale]
  ring

theorem SurfaceTest.adjunction_neg [IsAlgClosed K] (s : SurfaceTest v)
    (q : Component v R) (n : Kdot R < 0) :
    (-Kdot R-1)^2 ≤ EPI.Incidence.Coble.norm (projection R) := by
  rw [projected_square]
  linarith only [show Kdot R ≤ -1 by omega, q.adjunction s.marks]

theorem SurfaceTest.axis_neg [IsAlgClosed K] (s : SurfaceTest v) (q : Component v R)
    (n : Kdot R < 0) (y : pair ray (projection R)=0) :
    Kdot R = -1 ∧ ∃ j : ℤ, 0 < j ∧ projection R = j • ray := by
  have e := s.strict.component q
  obtain ⟨j,u,r⟩ := Cusp.primitive.coordinate e y
  have b := s.adjunction_neg q n
  rw [r,norm_scale,Cusp.primitive.square,mul_zero] at b
  have : -Kdot R-1 = 0 := by nlinarith only [b]
  exact ⟨by omega,j,u,r⟩
end

section
/-! For a prime in the null direction use primitivity and the strict bound on the height. -/
theorem SurfaceTest.negative_positive [IsAlgClosed K] (s : SurfaceTest v)
    (c : Kdot Q+1 = -h) (a : 0 < h) (l : h < pair Q ray)
    (t : 0 < (translateBy Q h).1) (u : h^2 < EPI.Incidence.Coble.norm (translateBy Q h))
    (q : Component v R) : 0 < pair (Q-canonical) R := by
  have y := s.strict.component q
  have p := (sq_nonneg _).trans_lt u
  have b : Future (translateBy Q h) := ⟨t,p.le⟩
  have d := Cusp.primitive.toNull.future.pairing y
  rcases lt_or_ge (Kdot R) 0 with k|k
  · rcases d.eq_or_lt with r|r
    · obtain ⟨z,j,i,w⟩ := s.axis_neg q k r.symm
      rw [adjoint_pair,c,z,w,scale_pair,projection_ray]
      have e := mul_le_mul_of_nonneg_right (show 1 ≤ j by omega) (a.trans l).le
      linarith only [e,l]
    have m := translated_pair (k := -Kdot R) b u y (s.adjunction_neg q k)
    rw [negative_pair c]
    linarith only [m,mul_le_mul_of_nonneg_left (show 1 ≤ pair ray (projection R) by omega) a.le]
  rw [negative_pair c]
  exact add_pos_of_pos_of_nonneg (hits b p y) (mul_nonneg a.le (add_nonneg d k))

theorem SurfaceTest.negative_sections [IsAlgClosed K] (s : SurfaceTest v)
    (q : Nonnegative Q) (c : Kdot Q+1 = -h) (a : 0 < h) (l : h < pair Q ray)
    (t : 0 < (translateBy Q h).1) (u : h^2 < EPI.Incidence.Coble.norm (translateBy Q h)) :
    (Module.finrank K (sections v Q):ℤ) = euler Q := by
  have b : 0 < EPI.Incidence.Coble.norm (Q-canonical) := by
    rw [adjoint_square,c,neg_sq]
    rw [translate_square] at u
    linarith only [u,mul_pos a (a.trans l)]
  apply adjoint_sections s.marks q b
  intro R r
  exact r.induction (P:=fun A => 0 ≤ pair (Q-canonical) A)
    (by simp [pair]) (fun _ g => (s.negative_positive c a l t u g).le)
    (fun _ _ i j => by rw [add_pair]; exact add_nonneg i j)

theorem SurfaceTest.signed_sections [IsAlgClosed K] (s : SurfaceTest v)
    (n : NullOne v) (q : Nonnegative Q)
    (l : Kdot Q+1 < 0 → |Kdot Q+1| < pair Q ray)
    (t : 0 < (translateBy Q |Kdot Q+1|).1)
    (u : (Kdot Q+1)^2+2*|Kdot Q+1| * pair Q ray < EPI.Incidence.Coble.norm (projection Q)) :
    (Module.finrank K (sections v Q):ℤ) = euler Q := by
  have m : |Kdot Q+1| ^ 2 < EPI.Incidence.Coble.norm (translateBy Q |Kdot Q+1|) := by
    rw [sq_abs,translate_square]
    linarith only [u]
  rcases lt_or_ge (Kdot Q+1) 0 with a|a
  · exact s.negative_sections q (by rw [abs_of_neg a,neg_neg]) (abs_pos.mpr a.ne) (l a) t m
  rw [abs_of_nonneg a] at t m
  exact s.shift_sections n q a t m
end

end
end EPI.Mixed
