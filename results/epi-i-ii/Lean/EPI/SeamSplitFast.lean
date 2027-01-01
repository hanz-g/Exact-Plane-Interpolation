import EPI.SeamSplitSufficient

/-! Identify the fast coefficient as the value at the pole and prove it is a unit. -/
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

def atPole (P : Matrix2 A) (F : Bin A) := atPair (-P.r) P.s F
def atZero (P : Matrix2 A) (G : Bin A) := atPair P.t (-P.q) G

structure Separates (P : Matrix2 A) (f : Fin 11 → A) (F G : Bin A) : Prop where
  frame : IsUnit P.det
  pole_unit : IsUnit (atPole P F)
  zero_unit : IsUnit (atZero P G)
  fast : inverse P F = C (atPole P F) * binary f
  slow : inverse P G = C (atZero P G) * X 0

theorem atPole_value (P : Matrix2 A) (F : Bin A) :
    atPair 0 1 (inverse P F) = atPole P F := by
  rw [inverse_value,mul_zero,zero_sub,mul_one,mul_zero,mul_one,zero_add,atPole]

theorem atZero_value (P : Matrix2 A) (G : Bin A) :
    atPair 1 0 (inverse P G) = atZero P G := by
  rw [inverse_value,mul_one,mul_zero,sub_zero,mul_one,mul_zero,add_zero,atZero]

theorem field_fast [Infinite K] (u : Function.Injective f) (d : P.det ≠ 0)
    (w : ∀ x y, atPair x y (Seam.polynomial v) = 0 ↔ ∃ i, P.right x y = f i * P.left x y) :
    IsUnit (atPole P (Seam.polynomial v)) ∧
    inverse P (Seam.polynomial v) = C (atPole P (Seam.polynomial v)) * binary f := by
  constructor
  · apply isUnit_iff_ne_zero.mpr
    intro a
    obtain ⟨i,k⟩ := (w (-P.r) P.s).mp a
    exact d (by unfold Matrix2.left Matrix2.right at k; unfold Matrix2.det;linear_combination k)
  obtain ⟨r,t⟩ := sufficient (P:=P) (v:=v) u fun i =>
    (w _ _).mpr ⟨i,by rw [(inverse_nodes ..).1,(inverse_nodes ..).2]⟩
  have y := congrArg (atPair 0 1) t
  rw [atPole_value,map_mul,pair_const,binary_one,mul_one] at y
  rw [y,t]
end
end EPI.Incidence.Coble.SplitSections
