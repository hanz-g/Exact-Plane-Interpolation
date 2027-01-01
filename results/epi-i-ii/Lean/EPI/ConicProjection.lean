import EPI.ConicRowExpansion
import EPI.ConicCases
import EPI.QuartetPolar

/-! Project a single moving quadruple to the common cokernel. At the
leading term the projection agrees with the output jet of the insertion. -/
namespace EPI.Quartet
open EPIOneMarkedRees EPI.PolynomialJet EPI.MarkedCenter EPI.PlaneLine BiranII
open MvPolynomial Module
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {a b c d : K × K} {m : ℕ} {f g : R K}

open EPI.Leading EPI.Collision EPI.Matching LinearMap Filter Conic EPI.Polar
namespace Cluster
variable {V U I : Type*} [AddCommGroup V] [Module K V] [AddCommGroup U] [Module K U]
  (C : V →ₗ[K] U) (q : I → Cluster K) (F : I → ∀ j, V →ₗ[K] Layer K j)
  [DecidableEq I]
  (i : Odd q) {s : K} (w : Model (q i.val) s)

def embed : Rows (q i.val).jets (q i.val).v.cutoff →ₗ[K] Codomain C q F :=
  (range (T C q F 0)).mkQ.comp ((inr K U _).comp
    (single K (fun j => Rows (q j).jets (q j).v.cutoff) i.val))

def conicPath : Path q :=
  fun t j => if h : i.val = j then h ▸ w.motion t else Motion.stay _

theorem conic_contribution (t : K) (x : Domain C q F) :
    contribution C q F (conicPath q i w t) i x =
      embed C q F i ((w.motion t).drift (F i.val) x.val) := by
  have e : conicPath q i w t i.val = w.motion t := by simp [conicPath]
  unfold contribution part
  rw [e]
  rfl

omit [DecidableEq I] in
theorem lifted_input (j : Fin (capacity q i)) (x : Domain C q F) :
    firstJet (o:=q i.val) s (restriction C q F i x) j =
      jet (inputCoeff C q F i) s (j.castLE (cap_in q i)) x :=
  (input_jet C q F i s _ x).symm

variable [CharZero K]

theorem embedded_output (j : Fin (capacity q i)) :
    embed C q F i ((q i.val).placed (Model.output i.property.2 s j)) =
      jet (outputCoeff C q F i) s (j.castLE (cap_out q i)) := by
  rw [output_jet]
  rfl

end Cluster

end
end EPI.Quartet
