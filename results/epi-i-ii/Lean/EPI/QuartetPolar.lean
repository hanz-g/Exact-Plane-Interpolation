import EPI.QuartetFirstRank
import EPI.PolarJets

/-! Use one moving configuration at each odd center. The hypothesis
below is the local expansion (8.3) for the actual compressed derivative,
with independent units allowed on the leading factors. -/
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
  [DecidableEq I]

abbrev Domain := ker (T C q F 0)
abbrev Codomain := Output q U ⧸ range (T C q F 0)
abbrev Path := K → ∀ j, Motion (q j)

def assemble (R : Odd q → Path q) (t : K) (j : I) : Motion (q j) :=
  if h : (q j).v.core.even = false ∧ 4 ≤ (q j).v.core.h then R ⟨j,h⟩ t j
  else Motion.stay (q j)

theorem assembled (R : Odd q → Path q) (i : Odd q) (t : K) :
    contribution C q F (assemble q R t) i = contribution C q F (R i t) i := by
  have e : assemble q R t i.val = R i t i.val := by rw [assemble,dite_eq_left i.property]
  unfold contribution part
  rw [e]

variable [CharZero K]

def PolarAt (i : Odd q) (p : K) : Prop :=
  ∃ (r : Path q) (v : Fin (capacity q i) → K → Codomain C q F)
      (f : Fin (capacity q i) → K → Dual K (Domain C q F)),
    Polar.Witness (fun t => contribution C q F (r t) i) (fun j => capacity q i - j.val) v f ∧
    (∀ j, ∃ u : Kˣ, f j 0 = u • jet (inputCoeff C q F i) p (j.castLE (cap_in q i))) ∧
    (∀ j, ∃ u : Kˣ, v j 0 = u • jet (outputCoeff C q F i) p (j.castLE (cap_out q i)))

theorem combine_expansions {p : Odd q → K} (e : ∀ i, PolarAt C q F i (p i)) :
    ∃ (r : Path q) (v : ∀ i, Fin (capacity q i) → K → Codomain C q F)
      (f : ∀ i, Fin (capacity q i) → K → Dual K (Domain C q F)),
      Polar.Expanded (fun i t => contribution C q F (r t) i) v f ∧
      Polar.Leading f (inputCoeff C q F) (cap_in q) p ∧
      Polar.Leading v (outputCoeff C q F) (cap_out q) p := by
  unfold PolarAt at e
  choose r v f h u w using e
  refine ⟨assemble q r,v,f,fun i => ?_,u,w⟩
  have t : (fun z => contribution C q F (assemble q r z) i) =
      (fun z => contribution C q F (r i z) i) := funext (assembled C q F r i)
  exact (congrArg (fun y => Polar.Witness y (fun j => capacity q i - j.val) (v i) (f i)) t).mpr
    (h i)

end Cluster

end
end EPI.Quartet
