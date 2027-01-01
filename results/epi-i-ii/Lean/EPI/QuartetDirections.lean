import EPI.QuartetCounts
import EPI.MatchBinary

/-! Restriction yields evaluation at (t,1) and its Taylor jets. Insertion
yields the projected derivatives of the line vanishing at this point.
The parameter must be shared on the two sides. -/
namespace EPI.Quartet
open EPIOneMarkedRees EPI.PolynomialJet EPI.MarkedCenter EPI.PlaneLine BiranII
open MvPolynomial Module
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {a b c d : K × K} {m : ℕ} {f g : R K}

open EPI.Leading EPI.Collision EPI.Matching LinearMap Filter
namespace Cluster
variable {V U I : Type*} [AddCommGroup V] [Module K V] [AddCommGroup U] [Module K U]
  (C : V →ₗ[K] U) (q : I → Cluster K) (F : I → ∀ j, V →ₗ[K] Layer K j)

def inputSize (i : Odd q) := (q i.val).v.core.h+1
def outputSize (i : Odd q) := (q i.val).v.core.h-4+1

theorem cap_in : capacity q ≤ inputSize q := by
  intro i
  have t := (q i.val).v.core.half
  change (q i.val).v.core.b-1 ≤ (q i.val).v.core.h+1
  omega

theorem cap_out : capacity q ≤ outputSize q := by
  intro i
  have t := (q i.val).v.core.half
  have u := i.property.2
  change (q i.val).v.core.b-1 ≤ (q i.val).v.core.h-4+1
  omega

def inputCoeff (i : Odd q) (j : Fin (inputSize q i)) :=
  (restriction C q F i).dualMap ((chart K (q i.val).v.core.h).dualBasis j)

theorem input_vectors (i : Odd q) :
    vectors K (inputCoeff C q F i) = range (restriction C q F i).dualMap :=
  vectors_apply (chart K (q i.val).v.core.h).dualBasis (restriction C q F i).dualMap

theorem input_jet (i : Odd q) (t : K) (j : Fin (inputSize q i)) (y : ker (T C q F 0)) :
    jet (inputCoeff C q F i) t j y =
      shift t _ (coordinates K _ (restriction C q F i y)) j := by
  rw [jet_pair]
  have e : (fun j => inputCoeff C q F i j y) = coordinates K _ (restriction C q F i y) := by
    funext k
    exact chart_dual k _
  rw [e]
  rfl

variable [DecidableEq I] [CharZero K]

def outputCoeff (i : Odd q) (j : Fin (outputSize q i)) :=
  projected C q F i (powerBasis K ((q i.val).v.core.h-4) j)

theorem output_vectors (i : Odd q) :
    vectors K (outputCoeff C q F i) = range (projected C q F i) :=
  vectors_apply (powerBasis K ((q i.val).v.core.h-4)) (projected C q F i)

theorem output_jet (i : Odd q) (t : K) (j : Fin (outputSize q i)) :
    jet (outputCoeff C q F i) t j =
      projected C q F i (jet (powerBasis K ((q i.val).v.core.h-4)) t j) :=
  jet_map _ _ _ _

end Cluster

end
end EPI.Quartet
