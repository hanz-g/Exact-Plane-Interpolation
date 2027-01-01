import EPI.SeamNormalBaseFree

/-! The whole exceptional locus of the strict transform, uniformly at all ten nodes. -/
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

variable {Q : Quartics (point e)}
open EPI.Leading EPI.Incidence.Coble.FastContacts
variable [CharZero K] [IsAlgClosed K]

theorem on_cone (l : Equation (point e) F) (j : Ten) (b : Bool) :
    eval (tangent (point e) j b) (top 2 (shift (site (point e) j) (Coble.affine F))) = 0 := by
  have h := ((affine_sextic e l).1.order j).1
  obtain ⟨a,g,m⟩ := source_scale e j b
  have t : eval (param (point e) j b) (Image.V (point e) 0) ≠ 0 := by
    rw [← pull_X,pull_at,eval_X,m,Pi.smul_apply,smul_eq_mul]
    simpa [planePoint] using g
  have z := (NormalBase.divides e j).tangent l h (pair_ne (point e) j) (pair_zero (point e) j b) t
  have r : (top 2 (shift (site (point e) j) (Coble.affine F))).IsHomogeneous 2 :=
    homogeneousComponent_isHomogeneous _ _
  rw [angular_derivative,r.eval_smul]
  exact mul_eq_zero_of_right _ z

theorem exceptional (l : Equation (point e) F) (j : Ten) (h : z 0 = 0) (i : Fin 2) :
    eval z (strict (site (point e) j) i 2 (Coble.affine F)) = 0 ↔
      ∃! b, Represents (tangent (point e) j b) i z := by
  have f : ExactOrder (site (point e) j) (Coble.affine F) 2 := (affine_sextic e l).1.order j
  constructor
  · rw [exceptional_value _ f.1 h]
    intro t
    have r := two_directions (homogeneousComponent_isHomogeneous _ _) f.initial
      (on_cone l j false) (on_cone l j true) (tangent_det e j) (ray_ne i _) t
    rcases r with q|q
    · exact ⟨false,⟨h,q⟩,fun _ w => represented_unique (tangent_det e j) w ⟨h,q⟩⟩
    exact ⟨true,⟨h,q⟩,fun _ w => represented_unique (tangent_det e j) w ⟨h,q⟩⟩
  rintro ⟨b,w,_⟩
  exact w.cone f.1 (on_cone l j b)
end
end EPI.Incidence.Coble.NormalBase
