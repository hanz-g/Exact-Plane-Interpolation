import EPI.SeamMixedClosed

/-! One plane triple and ten angular pairs on each surface chart, all given by polynomials. -/
namespace EPI.Incidence.Coble.MixedInverse
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPIOneMarkedRees EPI.PolynomialJet Image MvPolynomial
open EPI.Incidence.Coble.NormalBase
variable {K A B : Type*} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
variable {e : FieldOfDefinition →+* K} {x : Point K} {j : Ten} {n : Node}
variable {p : K × K} {F G : H 3 K} {d : ℕ} {Q : Quartics (point e)}
variable {u v w : Fin 2 → A} {P R : Fin 3 → A} {a b c : A} {i k : Fin 2}

open EPI.Incidence.Coble.PlaneOverlap EPI.Incidence.Coble.PlaneBlowup
variable {r : Patch} {s : PatchIndex} {z w₀ v₀ : Fin 2 → K} {j₀ : Ten}

def anchor (e : FieldOfDefinition →+* K) : PatchIndex → Fin 3 → H 2 K
  | .plain r => PlaneOverlap.coordinate r
  | .over j i => vector (fun k => X 0 * PlaneBlowup.ray i (X 1) k +
      C (markCoordinate (site (point e) j) k)) .front

def offset (e : FieldOfDefinition →+* K) (s : PatchIndex) (j : Ten) (k : Fin 2) :=
  anchor e s k.succ - C (markCoordinate (site (point e) j) k) * anchor e s 0

def bearing (e : FieldOfDefinition →+* K) (s : PatchIndex) (j : Ten) : Fin 2 → H 2 K :=
  match s with
  | .plain _ => offset e s j
  | .over l i => if j = l then PlaneBlowup.ray i (X 1) else offset e s j

theorem anchor_eval (e : FieldOfDefinition →+* K) (s : PatchIndex) (z : Fin 2 → K) :
    eval z ∘ anchor e s = proj e s z := by
  funext k
  cases s with
  | plain r =>
    cases r <;> fin_cases k <;> simp [proj,anchor,PlaneOverlap.coordinate,vector]
  | over j i =>
    fin_cases k <;> simp [proj,anchor,vector,source,(ray_diff i _ z z).1]

theorem offset_eval (e : FieldOfDefinition →+* K) (s : PatchIndex) (z : Fin 2 → K) (j : Ten) :
    eval z ∘ offset e s j = FastSmooth.projected (site (point e) j) (proj e s z) := by
  funext k
  rw [Function.comp_apply,offset,map_sub,map_mul,eval_C,← anchor_eval]
  rfl

theorem bearing_self (e : FieldOfDefinition →+* K) (j : Ten) (i : Fin 2) (z : Fin 2 → K) :
    eval z ∘ bearing e (.over j i) j = PlaneBlowup.ray i (z 1) := by
  simp only [bearing,ite_true]
  exact funext fun k => (ray_diff i k z z).1
end
end EPI.Incidence.Coble.MixedInverse
