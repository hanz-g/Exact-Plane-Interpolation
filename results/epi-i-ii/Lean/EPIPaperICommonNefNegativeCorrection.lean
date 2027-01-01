import EPIPaperICommonNefIntegralAdjunction

/-! The multiplicity term and the genus term contribute additively to the first cohomology. -/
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

def penalty (K : Type u) [Field K] (Y : Scheme.{u}) [Y.Over (Spec (.of K))] (a : ℕ) :=
  a.choose 2 + a * curveGenus K Y

theorem correction [IsAlgClosed K] [Infinite K] [IsIntegral C.subscheme]
    (c : C.IsEffectiveCartier) (e : divisor c = signed i B) (s : Coble.norm B = -1)
    (a : ℕ) (p : pair A B = -(a : ℤ)) (h : Effective v A) :
    Effective v (A-a • B) ∧
    betti K (signed i (A-a • B)) 0 = betti K (signed i A) 0 ∧
    TwoWeights.euler (A-a • B) = TwoWeights.euler A + penalty K C.subscheme a ∧
    betti K (signed i A) 1 = betti K (signed i (A-a • B)) 1 + penalty K C.subscheme a := by
  obtain ⟨t,r⟩ := peel i c e s a p
  have u := (effective_iff_sections i (A-a • B)).mpr ((effective_sections i h).trans_eq t.symm)
  have z : TwoWeights.euler (A-a • B) = TwoWeights.euler A + penalty K C.subscheme a := by
    rw [r,adjunction i c e,penalty,Nat.cast_add,Nat.cast_mul,add_assoc]
  refine ⟨u,t,z,?_⟩
  have k := betti_difference i _ h.1
  have l := betti_difference i _ u.1
  rw [z,t] at l
  omega

end
end EPI.Incidence.Coble.GeometricNef
