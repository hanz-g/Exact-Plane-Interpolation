import EPI.SeamCenterMeetResult

/-! Lift a residual divisibility test to a saturation identity for the two equations without assuming either quotient is a domain. -/
namespace EPI.Incidence.Coble.SeamFlat
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.PlaneBlowup EPI.Incidence.Coble.FastSmooth
open EPI.Incidence.Coble.NodeLocal EPI.Incidence.Coble.LocalDisk EPI.Incidence.Coble.ReesChange
open EPI.Incidence.Coble.Overlap EPI.Incidence.Coble.Normal EPI.Incidence.Coble.FastContacts
open EPI.Incidence.Coble.PlaneOverlap EPI.Incidence.Coble.CenterMeet
open EPIOneMarkedRees EPI.PolynomialJet Bridge
variable {K L : Type*} [Field K] [Field L] {A B R : Type*} [CommRing A] [CommRing B] [CommRing R]
variable {m n : ℕ} {j h a b d u v f g x : A} {σ : A →+* B}

structure Specialization (σ : A →+* B) (h : A) : Prop where
  onto : Function.Surjective σ
  exact : ∀ r, σ r = 0 ↔ h ∣ r
  param : ∀ r, h*r = 0 → r = 0

def DivisorTest (j g d : B) := ∀ q, j ∣ g*q → j ∣ d*q

theorem Specialization.parameter (l : Specialization σ h) : σ h = 0 :=
  (l.exact h).mpr dvd_rfl

theorem Specialization.eliminate [IsDomain B] (l : Specialization σ h)
    (w : σ f ≠ 0) (t : DivisorTest (σ f) (σ g) (σ d)) {p q : A}
    (k : h*x = f*p + g*q) : ∃ a b, d*x = f*a + g*b := by
  have n := congrArg σ k
  rw [map_mul,l.parameter,zero_mul,map_add,map_mul,map_mul] at n
  have u : σ f ∣ σ g*σ q := by
    refine ⟨-σ p,?_⟩
    rw [mul_neg]
    exact eq_neg_of_add_eq_zero_right n.symm
  obtain ⟨r,s⟩ := t _ u
  obtain ⟨y,rfl⟩ := l.onto r
  obtain ⟨b,B₀⟩ := (l.exact (d*q-f*y)).mp (by rw [map_sub,map_mul,map_mul,s,sub_self])
  have i : σ (d*p+g*y) = 0 := by
    apply mul_left_cancel₀ w
    rw [mul_zero,map_add,map_mul,map_mul]
    linear_combination -σ d * n - σ g * s
  obtain ⟨a,A₀⟩ := (l.exact _).mp i
  refine ⟨a,b,sub_eq_zero.mp (l.param _ ?_)⟩
  linear_combination d*k + f*A₀ + g*B₀
end
end EPI.Incidence.Coble.SeamFlat
