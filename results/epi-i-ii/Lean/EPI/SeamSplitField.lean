import EPI.SeamSplitFast

/-! The two transformed forms, with nonzero scalar factors, follow from the geometric zero tests. -/
namespace EPI.Incidence.Coble.SplitSections
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.Moments EPI.Incidence.Coble.LabelFrame EPI.Incidence.Coble.NewtonFrame
open MvPolynomial Bridge
variable {K A B : Type*} [Field K] [CommRing A] [CommRing B] {n m : ℕ}
variable {P Q : Matrix2 K} {F G : Bin K} {e : FieldOfDefinition →+* K}
variable {v : Fin (11+1) → K} {f : Fin 11 → K} {c d : K}

theorem linear_value (u : Fin (1+1) → A) (x y : A) :
    atPair x y (Seam.polynomial u) = u 0*x+u 1*y := by
  rw [eval_poly,Fin.sum_univ_two]
  simp

theorem field_slow [Infinite K] {u : Fin (1+1) → K} (d : P.det ≠ 0)
    (w : ∀ x y, atPair x y (Seam.polynomial u) = 0 ↔ P.left x y = 0) :
    IsUnit (atZero P (Seam.polynomial u)) ∧
    inverse P (Seam.polynomial u) = C (atZero P (Seam.polynomial u)) * X 0 := by
  constructor
  · apply isUnit_iff_ne_zero.mpr
    intro a
    have k := (w P.t (-P.q)).mp a
    exact d (by unfold Matrix2.left at k; unfold Matrix2.det;linear_combination k)
  have z := (w (-P.r) P.s).mpr (by unfold Matrix2.left;ring)
  rw [linear_value] at z
  apply pair_ext
  intro x y
  rw [inverse_value,map_mul,pair_const,pair_left,atZero,linear_value,linear_value]
  linear_combination y*z

theorem field [Infinite K] {u : Fin (1+1) → K} (l : Function.Injective f)
    (d : P.det ≠ 0)
    (w : ∀ x y, atPair x y (Seam.polynomial v) = 0 ↔ ∃ i, P.right x y = f i * P.left x y)
    (k : ∀ x y, atPair x y (Seam.polynomial u) = 0 ↔ P.left x y = 0) :
    Separates P f (Seam.polynomial v) (Seam.polynomial u) := by
  obtain ⟨a,b⟩ := field_fast l d w
  obtain ⟨y,z⟩ := field_slow d k
  exact ⟨isUnit_iff_ne_zero.mpr d,a,y,b,z⟩
end
end EPI.Incidence.Coble.SplitSections
