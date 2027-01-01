import EPI.SeamNormalBaseAngular

/-! The reduced angular coordinates give the projected velocities at both removed roots. -/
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

theorem angular_scale (e : FieldOfDefinition →+* K) (j : Ten) (u : Fin 2 → K) (c : K) :
    angular e j (c • u) = c^4 • angular e j u := by
  funext k
  exact (numerator_hom e j k).eval_smul _ _

theorem angular_derivative (e : FieldOfDefinition →+* K) (j : Ten) (b : Bool) :
    tangent (point e) j b =
      Image.diff (param (point e) j b) (pair (point e) j) (Image.run (ordered j,b)) •
        angular e j (param (point e) j b) := by
  funext k
  let x := point e
  let u := param x j b
  let a : Fin 2 → K := Image.run (ordered j,b)
  let p := site x j
  have d := follows x u a (originAt p k)
  have m : pull x (originAt p k) = pair x j * numerator e j k := divides e j k
  have c (t : K) : Image.diff (Image.atPair x u) (C t) (Image.along x u a) = 0 :=
    by simp [Image.diff]
  rw [m,diff_mul,show eval u (pair x j) = 0 from pair_zero x j b,zero_mul,
    zero_add,originAt,diff_sub,diff_mul,diff_x,diff_x,eval_C,c,mul_zero,add_zero] at d
  exact d.symm.trans (mul_comm _ _)

theorem angular_branch (e : FieldOfDefinition →+* K) (j : Ten) (b : Bool) :
    angular e j (param (point e) j b) ≠ 0 := by
  intro h
  apply tangent_ne e j b
  rw [angular_derivative,h,smul_zero]
end
end EPI.Incidence.Coble.NormalBase
