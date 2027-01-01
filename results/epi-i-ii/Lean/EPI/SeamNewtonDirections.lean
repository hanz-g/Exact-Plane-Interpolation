import EPI.SeamNewtonSections

/-! Explicit columns for the eleven sections and their pole. All pairwise determinants are units on the indicated open. -/
namespace EPI.Incidence.Coble.NewtonFrame
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.Moments EPI.Incidence.Coble.LabelFrame
open EPIOneMarkedRees EPI.PolynomialJet Bridge
open EPI.Incidence.Coble.FastContacts EPI.Incidence.Coble.NodeLocal EPI.Incidence.Coble.ReesChange
open EPI.Incidence.Coble.CenterMeet EPI.Incidence.Coble.LocalDisk EPI.Incidence.Coble.FastSmooth
variable {K A : Type*} [Field K] [CommRing A]
variable {e : FieldOfDefinition →+* K} {D : Expansion K 11} {E : Expansion K 1}
variable {M : Frame K} {z ν : Fin 2 → K} {x y : K}

def direction (P : Matrix2 A) (f : A) : A × A := ((sectionRow P f).2,-(sectionRow P f).1)
def pole (P : Matrix2 A) : A × A := (-P.r,P.s)
def area (x y : A × A) := x.1*y.2-x.2*y.1

theorem images (P : Matrix2 A) (f : A) :
    P.left (direction P f).1 (direction P f).2 = P.det ∧
    P.right (direction P f).1 (direction P f).2 = P.det*f ∧
    P.left (pole P).1 (pole P).2 = 0 ∧ P.right (pole P).1 (pole P).2 = P.det := by
  simp only [direction,sectionRow,Matrix2.left,Matrix2.right,pole,Matrix2.det]
  constructor
  · ring
  exact ⟨by ring,by ring,by ring⟩

theorem gap (P : Matrix2 A) (f g : A) :
    area (direction P f) (direction P g) = P.det*(g-f) ∧
    area (direction P f) (pole P) = P.det := by
  simp only [direction,sectionRow,area,pole,Matrix2.det]
  exact ⟨by ring,by ring⟩

theorem direction_zero (P : Matrix2 A) (f : A) :
    sectionEq P f (direction P f).1 (direction P f).2 = 0 := by
  rw [section_value,(images P f).1,(images P f).2.1,mul_comm,sub_self]

theorem gap_unit [CharZero K] (e : FieldOfDefinition →+* K) (σ : K →+* A)
    {P : Matrix2 A} (h : IsUnit P.det) {i j : Fin 11} (n : i ≠ j) :
    IsUnit (area (direction P (σ (parameters (point e) i)))
      (direction P (σ (parameters (point e) j)))) := by
  rw [(gap ..).1,← map_sub]
  exact h.mul ((isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr
    ((parameter_inj (point_solves e) (opens e)).ne n.symm))).map σ)
end
end EPI.Incidence.Coble.NewtonFrame
