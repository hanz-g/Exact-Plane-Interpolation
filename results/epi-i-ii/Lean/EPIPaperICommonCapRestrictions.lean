import EPIPaperICommonCapTranslation
import EPIPaperICommonCapRemoval

/-! Bound the dimension by restricting up to the last effective remainder -/

namespace EPI.Mixed
noncomputable section
set_option autoImplicit false
open EPI.Incidence.Coble EPI.Incidence.Marked TwoWeights Cusp FastCurve
open EPI.Incidence.Coble.Torsion
variable {K : Type*} [Field K] {v : Ten → K × K} {Q R X Y : Div}


section
/-! A last effective remainder along any primitive null direction -/
theorem null_sections [IsAlgClosed K] (s : ProjectionBound v)
    (i : Function.Injective v) (p : Primitive X) (z : 0 < h0 v Q) :
    ∃ n : ℕ, EPI.Incidence.Coble.Effective v (Q-n • X) ∧
      h0 v Q ≤ (n+1)*(pair Q X+1).toNat := by
  obtain ⟨f,a,r⟩ := p.equation s i
  generalize e : Q.1.toNat = d
  induction d using Nat.strong_induction_on generalizing Q with
  | ind d ih =>
    have t := a.restrict_le i r Q
    by_cases m : 0 < h0 v (Q-X)
    · have g := (h0_positive.mp m).1
      have l : (Q-X).1.toNat < d := by
        have u := p.degree
        rw [Prod.fst_sub] at g ⊢
        omega
      obtain ⟨n,k,b⟩ := ih _ l m rfl
      have y : pair (Q-X) X = pair Q X := by
        rw [sub_eq_add_neg,pair_add,pair_neg,show pair X X=0 from p.square]
        ring
      rw [y] at b
      refine ⟨n+1,?_,?_⟩
      · rwa [succ_nsmul,add_comm (n • X),← sub_sub]
      rw [Nat.add_mul (n+1),one_mul]
      omega
    exact ⟨0,by simpa using h0_positive.mp z,by simpa using
      (show h0 v Q ≤ (pair Q X+1).toNat by omega)⟩

theorem test_null (s : StrictBound v) (a : Null Y)
    (u : EPI.Incidence.Coble.Effective v Q) : 0 ≤ pair Q Y := by
  by_cases z : Q=0
  · simp [z,pair]
  have k := (s u z).pairing a.future
  rw [projection,pair_add,pair_scale,commute canonical Y,← Kdot,
    a.orth,mul_zero,add_zero] at k
  exact k
end

section
/-! Two integral restrictions on the last effective remainder -/
theorem remaining_square (p : Null X) (Q : Div) (n : ℕ) :
    EPI.Incidence.Coble.norm (projection (Q - n • X)) =
      EPI.Incidence.Coble.norm (projection Q) - 2*(n:ℤ)*pair Q X := by
  have t : Kdot ((n:ℤ) • X) = 0 := by rw [Kdot,pair_scale,← Kdot,p.orth,mul_zero]
  rw [projected_square,projected_square,k_sub,norm_sub,← natCast_zsmul,
    norm_scale,scale_pair,t,p.square]
  ring

theorem budget [IsAlgClosed K] (s : StrictBound v) (i : Function.Injective v)
    (a : Primitive X) (b : Null Y) (z : 0 < h0 v Q) :
    0 ≤ pair Q X ∧ ∃ n : ℕ,
      (n:ℤ)*pair X Y ≤ pair Q Y ∧
      2*(n:ℤ)*pair Q X ≤ EPI.Incidence.Coble.norm (projection Q) ∧
      h0 v Q ≤ (n+1)*(pair Q X+1).toNat := by
  obtain ⟨n,k,h⟩ := null_sections s.toBound i a z
  refine ⟨test_null s a.toNull (h0_positive.mp z),n,?_,?_,h⟩
  · have t := test_null s b k
    rw [← natCast_zsmul,sub_eq_add_neg,pair_add,pair_neg,pair_scale] at t
    omega
  have t := s.toBound.squared k
  rw [← projected_square,remaining_square a.toNull] at t
  exact sub_nonneg.mp t

theorem SurfaceTest.removes [IsAlgClosed K] (s : SurfaceTest v)
    (a : Primitive X) (b : Null Y) (g : pair X Y=9) (Q : Div) :
    EPI.Mixed.Effective.Site.Removes (h0 v Q) (pair Q Y/3) (pair Q X)
      (EPI.Incidence.Coble.norm (projection Q)) := by
  intro h
  obtain ⟨p,n,l,m,k⟩ := budget s.strict s.marks a b (by exact_mod_cast h : 0 < h0 v Q)
  rw [g] at l
  refine ⟨by exact_mod_cast p,?_,n,by positivity,?_,?_,?_⟩
  · exact_mod_cast (show pair Q X ≤ 2 ∨ 3 ≤ pair Q X by omega)
  · have y : (n:ℝ)*9 ≤ pair Q Y := by exact_mod_cast l
    linarith only [y]
  · exact_mod_cast m
  have y : (h0 v Q:ℤ) ≤ ((n:ℤ)+1)*(pair Q X+1) := by
    have u := Int.ofNat_le.mpr k
    rw [Int.natCast_mul,Int.natCast_add,Int.natCast_one,Int.toNat_of_nonneg (by omega)] at u
    exact u
  exact_mod_cast y
end

end
end EPI.Mixed
