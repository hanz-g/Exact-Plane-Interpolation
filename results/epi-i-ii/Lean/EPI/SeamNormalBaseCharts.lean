import EPI.SeamNormalBaseAway

/-! One definition of the plane equation and its strict transform on all 23 surface charts. -/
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

inductive PatchIndex
  | plain (r : Patch)
  | over (j : Ten) (i : Fin 2)

def curve (e : FieldOfDefinition →+* K) (F : H 3 K) : PatchIndex → H 2 K
  | .plain r => PlaneOverlap.dehom K r F
  | .over j i => strict (site (point e) j) i 2 (Coble.affine F)

def avoid (e : FieldOfDefinition →+* K) : PatchIndex → (Fin 2 → K) → Prop
  | .plain r => SplitSections.excluded e r
  | .over j i => SplitSections.omitted e (site (point e) j) i

def rows (Q : Quartics (point e)) : PatchIndex → Fin 2 → Fin 2 → H 2 K
  | .plain r => ordinaryQ Q r
  | .over j i => radialQ Q j i

def proj (e : FieldOfDefinition →+* K) : PatchIndex → (Fin 2 → K) → Fin 3 → K
  | .plain r,z => vector z r
  | .over j i,z => vector (source (site (point e) j) i z) .front

def Match (e : FieldOfDefinition →+* K) (u : Fin 2 → K) : PatchIndex → (Fin 2 → K) → Prop
  | .plain r,z => Parallel (vector z r) (Image.atPair (point e) u)
  | .over j i,z => Parallel (vector (source (site (point e) j) i z) .front) (Image.atPair (point e) u) ∧
      Parallel (PlaneBlowup.ray i (z 1)) (angular e j u)

theorem proj_ne (e : FieldOfDefinition →+* K) (s : PatchIndex) (z : Fin 2 → K) :
    proj e s z ≠ 0 := by
  cases s with
  | plain r => exact CenterMeet.chart_not_zero r z
  | over j i => exact CenterMeet.chart_not_zero .front _

theorem Match.plane {s : PatchIndex} (m : Match e u s z) :
    Parallel (proj e s z) (Image.atPair (point e) u) := by
  cases s
  · exact m
  exact m.1

theorem proj_zero [CharZero K] [IsAlgClosed K] {s : PatchIndex}
    (l : Equation (point e) F) (h : eval z (curve e F s) = 0) : eval (proj e s z) F = 0 := by
  cases s with
  | plain r => rw [proj,← CenterMeet.dehom_value];exact h
  | over j i =>
    have g : Coble.affine F ∈ markedIdeal (site (point e) j) ^ 2 :=
      ((affine_sextic e l).1.order j).1
    rw [proj,← eval_aff,strict_value i z g,show eval z (strict _ _ _ _) = 0 from h,mul_zero]
end
end EPI.Incidence.Coble.NormalBase
