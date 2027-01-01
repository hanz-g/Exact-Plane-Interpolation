import EPI.CobleGenus

/-! A nontrivial multiplier on a plane prime compares restriction dimensions at all sufficiently high degrees. This gives intersection positivity with prescribed signed orders. -/
namespace EPI.Incidence.Coble
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial
variable {K : Type*} [Field K] {v : Ten → K × K} {a b : Div}

open Module
variable {f j : R K} {z : Div} {n : ℕ}

open LinearMap

theorem monic_restriction (h : Prime f) (l : j ∈ sections v b) (n : ¬ f ∣ j)
    (d : 0 ≤ a.1) (e : 0 ≤ b.1) :
    finrank K (W v f a) ≤ finrank K (W v f (a+b)) := by
  let := in_domain h
  have u : res f j ∈ W v f b := mem_W.mpr ⟨j,l,rfl⟩
  let M : W v f a →ₗ[K] W v f (a+b) :=
    ((mulRight K (res f j)).domRestrict _).codRestrict _
      fun x => restriction_mul d e x.property u
  have nz : res f j ≠ 0 := mt res_zero.mp n
  exact finrank_le_finrank_of_injective (f:=M) (fun _ _ t =>
    Subtype.ext (mul_right_cancel₀ nz (congrArg Subtype.val t)))

theorem Actual.intersection (u : Actual v a f) (inj : Function.Injective v) (h : Prime f)
    (l : j ∈ sections v b) (e : 0 ≤ b.1) (n : ¬ f ∣ j) : 0 ≤ pair b a := by
  let m (i : Ten) := a.2 i + |b.2 i|
  have x (i : Ten) : a.2 i ≤ m i := le_add_of_nonneg_right (abs_nonneg _)
  have y (i : Ten) : a.2 i ≤ (m+b.2) i := by
    rw [Pi.add_apply]
    unfold m
    have := neg_le_abs (b.2 i)
    omega
  obtain ⟨r,hr,s⟩ := u.curve_high inj x
  obtain ⟨k,hk,t⟩ := u.curve_high inj y
  let c : Div := (r+k,m)
  have p := s c rfl (by change r ≤ r+k;omega)
  have q := t (c+b) rfl (by change k ≤ r+k+b.1;omega)
  rw [pair_add] at q
  have := monic_restriction (a:=c) h l n (by change 0 ≤ r+k;omega) e
  omega

theorem Actual.nonpositive (u : Actual v a f) (inj : Function.Injective v) (h : Prime f)
    (l : j ∈ sections v J) (n : ¬ f ∣ j) : Kdot a ≤ 0 := by
  have t := u.intersection inj h l (by decide) n
  rw [marked_J,pair_scale,commute] at t
  unfold Kdot
  omega

end
end EPI.Incidence.Coble
