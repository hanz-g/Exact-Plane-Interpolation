import EPI.SeamMomentsCoordinates

/-! The pole and the unordered fast roots determine the full projective coordinate frame over any algebra of the marked characteristic-zero field. -/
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

variable {I : Ideal A} {d x₀ : A}

variable {M N : Coordinates A}

theorem Coordinates.proportional (l : Distinct f) (w : IsUnit (Fintype.card ι : A))
    (u : IsUnit (moment f 2)) (v : IsUnit (moment f 3))
    (h : ∀ x y, M.firstRow x y = 0 → N.firstRow x y = 0)
    (k : ∀ x y, productAt f (M.firstRow x y) (M.secondRow x y) = 0 →
      productAt f (N.firstRow x y) (N.secondRow x y) = 0) :
    ∃ a, IsUnit a ∧ ∀ x y, N.firstRow x y = a*M.firstRow x y ∧
      N.secondRow x y = a*M.secondRow x y := by
  obtain ⟨n,p,q,r⟩ := scalar_test l w u v h k
  have d := M.det
  obtain ⟨z,t⟩ := isUnit_iff_exists_inv.mp d
  refine ⟨z*(N.p*M.s-N.q*M.r),(IsUnit.of_mul_eq_one_right _ t).mul n,fun x y => ?_⟩
  constructor
  · apply d.mul_left_cancel
    rw [← mul_assoc,← mul_assoc,t,one_mul]
    unfold firstRow
    linear_combination (M.r*x+M.s*y)*r
  apply d.mul_left_cancel
  rw [← mul_assoc,← mul_assoc,t,one_mul,← p]
  unfold secondRow
  linear_combination (M.p*x+M.q*y)*q

theorem marked_proportional [CharZero K] (e : FieldOfDefinition →+* K) (σ : K →+* A)
    (h : ∀ x y, M.firstRow x y = 0 → N.firstRow x y = 0)
    (k : ∀ x y, productAt (σ ∘ parameters (point e)) (M.firstRow x y) (M.secondRow x y) = 0 →
      productAt (σ ∘ parameters (point e)) (N.firstRow x y) (N.secondRow x y) = 0) :
    ∃ a, IsUnit a ∧ ∀ x y, N.firstRow x y = a*M.firstRow x y ∧
      N.secondRow x y = a*M.secondRow x y := by
  have w : IsUnit (Fintype.card (Fin 11) : K) := by
    rw [Fintype.card_fin,isUnit_iff_ne_zero]
    norm_num
  have t := w.map σ
  rw [map_natCast] at t
  have u := (isUnit_iff_ne_zero.mpr (marked_two e)).map σ
  have v := (isUnit_iff_ne_zero.mpr (marked_three e)).map σ
  rw [moment_map] at u v
  refine Coordinates.proportional ?_ t u v h k
  intro i j n
  have d := (parameter_inj (point_solves e) (opens e)).ne n
  have b := (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr d)).map σ
  rw [map_sub] at b
  exact b
end
end EPI.Incidence.Coble.Moments
