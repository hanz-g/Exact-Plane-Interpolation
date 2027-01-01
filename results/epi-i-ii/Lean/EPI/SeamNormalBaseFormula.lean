import EPI.SeamNormalBaseCoordinates

/-! A common homogeneous denominator of degree six or ten for the forward map. -/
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

def denominator (e : FieldOfDefinition →+* K) : PatchIndex → H 2 K
  | .plain r => Image.V (point e) (PlaneOverlap.axis r)
  | .over j i => Image.V (point e) 0 * NormalBase.numerator e j i

def components (e : FieldOfDefinition →+* K) : PatchIndex → Fin 2 → H 2 K
  | .plain r => fun k => Image.V (point e) (free r k)
  | .over j i => ![pair (point e) j * NormalBase.numerator e j i ^ 2,
      Image.V (point e) 0 * NormalBase.numerator e j i.rev]

def degree : PatchIndex → ℕ
  | .plain _ => 6
  | .over _ _ => 10

theorem denominator_degree (e : FieldOfDefinition →+* K) (s : PatchIndex) :
    (denominator e s).IsHomogeneous (degree s) := by
  cases s with
  | plain r => exact V_degree _ _
  | over j i => exact (V_degree (point e) 0).mul (numerator_hom e j i)

theorem components_degree (e : FieldOfDefinition →+* K) (s : PatchIndex) (k : Fin 2) :
    (components e s k).IsHomogeneous (degree s) := by
  cases s with
  | plain r => exact V_degree _ _
  | over j i =>
    fin_cases k
    · exact (pair_deg (point e) j).mul ((numerator_hom e j i).pow 2)
    exact (V_degree (point e) 0).mul (numerator_hom e j i.rev)

theorem eval_V (x : Point K) (i : Fin 3) (u : Fin 2 → K) :
    eval u (Image.V x i) = Image.atPair x u i := by rw [← pull_X,pull_at,eval_X]
end
end EPI.Incidence.Coble.NormalBase
