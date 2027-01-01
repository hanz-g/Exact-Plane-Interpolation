import EPI.SeamLabelUniqueChange

/-! A normalized affine coordinate from two moments, computable with any numbering and affine frame. -/
namespace EPI.Incidence.Coble.LabelFrame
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
open EPI.Incidence.Coble.PlaneOverlap EPI.Incidence.Coble.Torsion
open EPI.Incidence.Coble.CenterMeet EPI.Incidence.Coble.Moments
variable {K L : Type*} [Field K] [Field L] {A B : Type*} [CommRing A] [CommRing B]
open Bridge
variable {ι : Type*} [Fintype ι] {f g : ι → A} {a b : A} {x : Point K}
variable {e : FieldOfDefinition →+* K} {n : ℕ}


open Bridge
variable {ι : Type*} [Fintype ι] {p : ι → K} {c₁ c₂ : K}

def intrinsic (p : ι → K) (z : K) :=
  ((Fintype.card ι : K) * z - ∑ i, p i) * moment p 2 / moment p 3

theorem intrinsic_perm (p : ι → K) (σ : Equiv.Perm ι) (z : K) :
    intrinsic (p ∘ σ) z = intrinsic p z := by
  simp only [intrinsic,moment_perm,Function.comp_apply,Equiv.sum_comp]

theorem intrinsic_affine (p : ι → K) (h : c₁ ≠ 0) (c₂ z : K) :
    intrinsic (fun i => c₁*p i + c₂) (c₁*z + c₂) = intrinsic p z := by
  rw [intrinsic,intrinsic,moment_affine,moment_affine,sum_add_distrib,← mul_sum,
    sum_const,card_univ,nsmul_eq_mul]
  rw [show ((Fintype.card ι : K)*(c₁*z+c₂) - (c₁*∑ i, p i + (Fintype.card ι : K)*c₂)) *
      (c₁^2*moment p 2) = c₁^3*(((Fintype.card ι : K)*z - ∑ i, p i)*moment p 2) by ring]
  exact mul_div_mul_left _ _ (pow_ne_zero _ h)

theorem intrinsic_inj (n : (Fintype.card ι : K) ≠ 0)
    (s : moment p 2 ≠ 0) (t : moment p 3 ≠ 0) : Function.Injective (intrinsic p) := by
  intro u v k
  unfold intrinsic at k
  exact mul_left_cancel₀ n (sub_left_inj.mp (mul_right_cancel₀ s ((div_left_inj₀ t).mp k)))

theorem marked_intrinsic [CharZero K] (e : FieldOfDefinition →+* K) :
    Function.Injective (intrinsic (parameters (point e)) ∘ parameters (point e)) :=
  (intrinsic_inj (by simp) (marked_two e) (marked_three e)).comp
    (parameter_inj (point_solves e) (opens e))
end
end EPI.Incidence.Coble.LabelFrame
