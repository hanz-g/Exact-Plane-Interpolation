import EPIPaperICommonNefRemoveIntegral

/-! The exact correction for removing a negative component of square −1, without assuming smoothness. -/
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
variable {B : Div} {C : (general v).IdealSheafData}

theorem peel [IsIntegral C.subscheme] (c : C.IsEffectiveCartier)
    (e : divisor c = signed i B) (s : Coble.norm B = -1)
    (a : ℕ) (p : pair A B = -(a : ℤ)) :
    betti K (signed i (A-a • B)) 0 = betti K (signed i A) 0 ∧
    TwoWeights.euler (A-a • B) =
      TwoWeights.euler A + a.choose 2 + (a : ℤ) * TwoWeights.euler (-B) := by
  induction a generalizing A with
  | zero => simp
  | succ a ih =>
    push_cast at p
    have q : pair (A-B) B = -(a : ℤ) := by rw [step_pair s]; omega
    obtain ⟨t,f⟩ := ih q
    rw [succ_nsmul',← sub_sub]
    refine ⟨t.trans (remove_integral i c e (by omega)),?_⟩
    rw [f,step_chi,p,Nat.choose_succ_succ,Nat.choose_one_right]
    push_cast
    ring

end
end EPI.Incidence.Coble.GeometricNef
