import EPIPaperICommonNefNegativeCorrection

/-! The speciality implication holds for every integral curve of square −1, including singular ones. -/
namespace EPI.Incidence.Coble.GeometricNef
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MonoidalCategory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualSiteTensorSection EPI.ActualOpenDualFrame EPI.ActualNormalConnecting
open BiranII.NativeClosedLineDiagram BiranII.NativeIdealLineMultiplication
open BiranII.NativeClosedIdealLineExact
open TauCeti.AlgebraicGeometry (LineBundleClass InvertibleSheaf)
open TauCeti.AlgebraicGeometry.LineBundleClass (mk mk_eq_mk_iff mk_surjective)
open TauCeti.AlgebraicGeometry.Chow
open scoped AlgebraicGeometry
universe u
open EPI.Directional BiranII EPIShared.ActualAtSitesMatrix
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.Normal Cusp
open EPIPaperI.CriticalProjectiveX0WeightFrame EPIOneMarkedRees
open ProjectiveMarks BlowCenter CentreCohomology Hartogs BlowBase
open TwoWeights.Lattice
attribute [local instance] Hartogs.over MvPolynomial.gradedAlgebra
variable {K : Type u} [Field K] {v : Ten → K × K} (i : Function.Injective v)

variable {w : Ten → ℝ} {U : Set (Ten → ℝ)}

open Scheme.IdealSheafData TopologicalSpace Order
open EPI.PolynomialJet Bridge
variable {X : Scheme.{u}} {I J : X.IdealSheafData}

open TauCeti.AlgebraicGeometry (SchemeWeilDivisor CodimensionOnePoint)
open TauCeti.AlgebraicGeometry.Scheme.CartierDivisor

open EPI.Ten.Nagata
variable {A : Div}
open TauCeti.AlgebraicGeometry (projectiveLine)
attribute [local instance] overClosed
variable {B : Div} {C : (general v).IdealSheafData}

theorem positive_penalty (a : ℕ) (t : 2 ≤ a ∨ (a = 1 ∧ 0 < curveGenus K C.subscheme)) :
    0 < penalty K C.subscheme a := by
  unfold penalty
  rcases t with h|⟨rfl,h⟩
  · exact Nat.add_pos_left (Nat.choose_pos h) _
  simpa using h

theorem special [IsAlgClosed K] [Infinite K] [IsIntegral C.subscheme]
    (c : C.IsEffectiveCartier) (e : divisor c = signed i B) (s : Coble.norm B = -1)
    (a : ℕ) (p : pair A B = -(a : ℤ)) (h : Effective v A)
    (t : 2 ≤ a ∨ (a = 1 ∧ 0 < curveGenus K C.subscheme)) :
    (TwoWeights.euler A).toNat < betti K (signed i A) 0 := by
  have k := betti_difference i _ h.1
  have l := (correction i c e s a p h).2.2.2
  have b := effective_sections i h
  have m := positive_penalty a t
  omega

end
end EPI.Incidence.Coble.GeometricNef
