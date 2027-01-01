import EPI.SeamNormalBaseMark

/-! The quadratic factor over each marked point has simple zeros at both branch parameters. -/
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

def line (x : Point K) (j : Ten) (b : Bool) := vanishAt (param x j b)
def pair (x : Point K) (j : Ten) := line x j false * line x j true

theorem line_prime (x : Point K) (j : Ten) (b : Bool) :
    Prime (line x j b) := branch_prime (branch_ne x _)

theorem other_line (e : FieldOfDefinition →+* K) (j : Ten) (b : Bool) :
    eval (param (point e) j b) (line (point e) j (!b)) ≠ 0 := by
  rw [line,vanishing]
  apply (branch_sep (opens e)).distinct
  simp

theorem pair_ne (x : Point K) (j : Ten) : pair x j ≠ 0 :=
  mul_ne_zero (line_prime ..).ne_zero (line_prime ..).ne_zero

theorem pair_deg (x : Point K) (j : Ten) : (pair x j).IsHomogeneous 2 :=
  (linear_vanish _).mul (linear_vanish _)

theorem pair_zero (x : Point K) (j : Ten) (b : Bool) :
    eval (param x j b) (pair x j) = 0 := by
  cases b <;> simp [pair,line,vanish_self]

theorem pair_simple (e : FieldOfDefinition →+* K) (j : Ten) (b : Bool) :
    Image.diff (param (point e) j b) (pair (point e) j) (Image.run (ordered j,b)) ≠ 0 := by
  have t : pair (point e) j = line (point e) j b * line (point e) j (!b) := by
    cases b
    · rfl
    exact mul_comm _ _
  rw [t,diff_mul,show eval _ (line (point e) j b) = 0 from vanish_self _,zero_mul,
    zero_add]
  apply mul_ne_zero (other_line e j b)
  rw [line,diff_vanish]
  exact in_chart _ _
end
end EPI.Incidence.Coble.NormalBase
