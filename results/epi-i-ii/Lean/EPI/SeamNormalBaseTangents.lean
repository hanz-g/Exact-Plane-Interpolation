import EPI.SeamNormalBaseQuartics

/-! Uniform affine representatives of all ten marked sites and their two tangent lines. -/
namespace EPI.Incidence.Coble.NormalBase
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Image
open EPI.Incidence.Coble.Normal EPI.Incidence.Coble.FastCurve
open EPI.Incidence.Coble.FastSmooth EPI.Incidence.Coble.PlaneBlowup
variable {K : Type*} [Field K] {e : FieldOfDefinition →+* K} {x : Point K}
variable {i k l : Fin 2} {u v z w : Fin 2 → K} {P B : Fin 3 → K}
variable {j : Ten} {n : Node} {b : Bool} {F : H 3 K} {p : K × K}
variable {f : H 2 K} {q : Fin 2 → H 3 K} {a c : K}

def param (x : Point K) (j : Ten) (b : Bool) := branch x (ordered j,b)

def tangent (x : Point K) (j : Ten) (b : Bool) :=
  projected (site x j) (Image.velocity x (ordered j,b))

theorem source_scale [CharZero K] (e : FieldOfDefinition →+* K) (j : Ten) (b : Bool) :
    ∃ c : K, c ≠ 0 ∧ Image.atPair (point e) (param (point e) j b) =
      c • planePoint (site (point e) j) := by
  have t := Coble.homogeneous e j
  change Image.atPair (point e) (param (point e) j false) =
    _ • planePoint (site (point e) j) at t
  cases b
  · exact ⟨_,Coble.chart e j,t⟩
  have h := paired (opens e) (point_solves e) (ordered j)
  have z := ratio_ne (opens e) (ordered j)
  refine ⟨(Image.ratio (point e) (ordered j))⁻¹ * pointOn (point e) j 0,
    mul_ne_zero (inv_ne_zero z) (Coble.chart e j),?_⟩
  rw [mul_smul,← t,param,param,h,inv_smul_smul₀ z]

theorem tangent_det (e : FieldOfDefinition →+* K) (j : Ten) :
    wedge (tangent (point e) j false) (tangent (point e) j true) ≠ 0 := by
  have t := Coble.homogeneous e j
  change Image.mark (point e) (ordered j) = _ • planePoint (site (point e) j) at t
  have d := branch_det (opens e) (ordered j)
  rw [t,projection_det] at d
  exact right_ne_zero_of_mul d

theorem tangent_ne (e : FieldOfDefinition →+* K) (j : Ten) (b : Bool) :
    tangent (point e) j b ≠ 0 := FastContacts.vector_nonzero (tangent_det e j) b

theorem param_ne (x : Point K) (j : Ten) (b : Bool) : param x j b ≠ 0 := by
  obtain ⟨k,a⟩ := branch_ne x (ordered j,b)
  exact fun h => a (congrFun h k)
end
end EPI.Incidence.Coble.NormalBase
