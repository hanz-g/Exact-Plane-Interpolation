import EPI.SeamNormalBaseRead

/-! The two inverse rows on ordinary and exceptional charts recover the actual parameters. -/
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

def ordinaryQ (Q : Quartics (point e)) (r : Patch) (i k : Fin 2) :=
  PlaneOverlap.dehom K r (Q.forms i k)

def radialQ (Q : Quartics (point e)) (j : Ten) (i l k : Fin 2) :=
  strict (site (point e) j) i 1 (Coble.affine (Q.forms l k))

def values (q : Fin 2 → Fin 2 → H 2 K) (z : Fin 2 → K) (i k : Fin 2) := eval z (q i k)

theorem ordinary_values [CharZero K] (Q : Quartics (point e)) (h : u ≠ 0)
    (g : ¬ OnMark (point e) P) (n : P ≠ 0) (t : Parallel P (Image.atPair (point e) u)) :
    Encodes (fun i k => eval P (Q.forms i k)) u := by
  have d := (conductor_outside _ _).mpr (no_branch e g t h)
  obtain ⟨c,p⟩ := t.scale (atPair_ne (opens e) (point_solves e) h)
  have m : c ≠ 0 := fun r => n (by rw [p,r,zero_smul])
  refine ⟨h,c^4*eval u (conductor (point e)),mul_ne_zero (pow_ne_zero _ m) d,fun i k => ?_⟩
  dsimp only
  rw [p,((Q.inv i).type k).eval_smul,Q.restrict]
  ring

theorem ordinary_read [CharZero K] (Q : Quartics (point e)) (h : u ≠ 0)
    (g : ¬ OnMark (point e) (vector z r))
    (t : Parallel (vector z r) (Image.atPair (point e) u)) :
    Encodes (values (ordinaryQ Q r) z) u := by
  have w : values (ordinaryQ Q r) z = fun i k => eval (vector z r) (Q.forms i k) :=
    funext fun i => funext fun k => CenterMeet.dehom_value r (Q.forms i k) z
  rw [w]
  exact ordinary_values Q h g (CenterMeet.chart_not_zero _ _) t

theorem exceptional_read [CharZero K] (Q : Quartics (point e))
    (g : Represents (tangent (point e) j b) i z) :
    Encodes (values (radialQ Q j i) z) (param (point e) j b) := by
  obtain ⟨h,v,n,w⟩ := g
  obtain ⟨c,m,a⟩ := branch_linear Q j b
  refine ⟨param_ne _ j b,c/v,div_ne_zero m n,fun l k => ?_⟩
  have t := a l k
  rw [w,map_smul,smul_eq_mul] at t
  rw [values,radialQ,linear_value _ (through_site Q j l k) h]
  apply mul_left_cancel₀ n
  rw [t]
  field_simp
end
end EPI.Incidence.Coble.NormalBase
