import EPI.SeamMomentsRigid

/-! Any nonconstant affine transformation that carries each marked value into the same finite set fixes all eleven labels. -/
namespace EPI.Incidence.Coble.Moments
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.FastSmooth EPI.Incidence.Coble.FastContacts
open EPIOneMarkedRees EPI.PolynomialJet Bridge
variable {K L : Type*} [Field K] [Field L] {A B : Type*} [CommRing A] [CommRing B]
variable {ι : Type*} [Fintype ι] {f g : ι → A} {a b : A} {x : Point K}
variable {e : FieldOfDefinition →+* K} {n : ℕ}

variable {p : ι → K} {α β u v r s : K} {M N : Frame K} {j : Fin 11}

theorem perm_of_closed (h : Function.Injective p) (a : α ≠ 0)
    (l : ∀ i, ∃ j, p j = α*p i + β) :
    ∃ w : Equiv.Perm ι, ∀ i, p (w i) = α*p i + β := by
  choose w k using l
  have u : Function.Injective w := by
    intro i j e
    have d := congrArg p e
    rw [k,k] at d
    exact h (mul_left_cancel₀ a (add_right_cancel d))
  exact ⟨Equiv.ofBijective w (Finite.injective_iff_bijective.mp u),k⟩

theorem marked_rigid [CharZero K] (e : FieldOfDefinition →+* K) (a : α ≠ 0)
    (l : ∀ i, ∃ j, parameters (point e) j = α*parameters (point e) i + β) :
    α = 1 ∧ β = 0 := by
  obtain ⟨w,t⟩ := perm_of_closed (parameter_inj (point_solves e) (opens e)) a l
  exact rigid (by rw [Fintype.card_fin, isUnit_iff_ne_zero]; norm_num) (isUnit_iff_ne_zero.mpr (marked_two e))
    (isUnit_iff_ne_zero.mpr (marked_three e)) w t

theorem fixed_labels [CharZero K] (e : FieldOfDefinition →+* K) (a : α ≠ 0)
    (l : ∀ i, ∃ j, parameters (point e) j = α*parameters (point e) i + β)
    {i j : Fin 11} (d : parameters (point e) j = α*parameters (point e) i + β) : j = i := by
  obtain ⟨h,k⟩ := marked_rigid e a l
  rw [h,k,one_mul,add_zero] at d
  exact parameter_inj (point_solves e) (opens e) d
end
end EPI.Incidence.Coble.Moments
