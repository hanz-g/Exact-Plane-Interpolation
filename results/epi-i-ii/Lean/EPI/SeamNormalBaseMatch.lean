import EPI.SeamNormalBaseAngle

/-! The normalized parametrization distinguishes the two points above each node. -/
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
open EPI.Incidence.Coble.PlaneOverlap EPI.Incidence.Coble.FastContacts
variable {r : Patch}
variable {s : PatchIndex}

theorem Match.scale (m : Match e u s z) (c : K) : Match e (c • u) s z := by
  have h : Image.atPair (point e) (c • u) = c^6 • Image.atPair (point e) u :=
    atRing_smul (point e) u c
  have k {p q : Fin 3 → K} (a : Parallel p q) : Parallel p (c^6 • q) := by
    intro i j
    simp only [Pi.smul_apply,smul_eq_mul]
    linear_combination c^6 * a i j
  cases s with
  | plain r =>
    rw [Match,h]
    exact k m
  | over j i =>
    rw [Match,h,angular_scale]
    refine ⟨k m.1,fun i k => ?_⟩
    simp only [Pi.smul_apply,smul_eq_mul]
    linear_combination c^4 * m.2 i k

theorem front_origin (p : K × K) (i : Fin 2) (h : z 0 = 0) :
    vector (source p i z) .front = planePoint p := by
  rw [(radial p i h).1]
  rfl

theorem end_match [CharZero K] (e : FieldOfDefinition →+* K) (h : z 0 = 0) (j : Ten)
    (i : Fin 2) (b : Bool) :
    Match e (param (point e) j b) (.over j i) z ↔ Represents (tangent (point e) j b) i z := by
  rw [Match,front_origin _ _ h]
  obtain ⟨_,_,d⟩ := source_scale e j b
  have g := Parallel.of_scale (angular_derivative e j b)
  refine ⟨fun a => ?_,fun p => ⟨(Parallel.of_scale d).symm,?_⟩⟩
  · have t := g.trans (angular_branch e j b) a.2.symm
    obtain ⟨v,w⟩ := t.scale (ray_ne _ _)
    exact ⟨h,v,fun r => tangent_ne e j b (by rw [w,r,zero_smul]),w⟩
  obtain ⟨_,_,_,r⟩ := p
  exact (Parallel.of_scale r).symm.trans (tangent_ne e j b) g
end
end EPI.Incidence.Coble.NormalBase
