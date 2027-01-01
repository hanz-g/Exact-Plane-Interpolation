import EPIPaperICommonNefResidualPower

/-! Intrinsic statement with a line bundle, an integral Cartier subscheme and actual intersection numbers. -/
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

include i in
theorem speciality [IsAlgClosed K] [Infinite K] [IsIntegral C.subscheme]
    (L : LineBundleClass (general v)) (h : 0 < betti K L 0)
    (c : C.IsEffectiveCartier)
    (s : classIntersectionNumber K (general v) (divisor c) (divisor c) = -1)
    (a : ℕ) (p : classIntersectionNumber K (general v) L (divisor c) = -(a : ℤ)) :
    let M := L * (mk c.toInvertibleSheaf)^a
    betti K M 0 = betti K L 0 ∧
    euler K M = euler K L + penalty K C.subscheme a ∧
    betti K L 1 = betti K M 1 + penalty K C.subscheme a ∧
    ((2 ≤ a ∨ (a = 1 ∧ 0 < curveGenus K C.subscheme)) →
      (euler K L).toNat < betti K L 0) := by
  obtain ⟨A,rfl⟩ := signed_surjective i L
  obtain ⟨B,b⟩ := signed_surjective i (divisor c)
  have l := b.symm
  obtain ⟨r,t⟩ := actual_pair i A c l
  rw [r] at p
  rw [t] at s
  have d := (effective_iff_sections i A).mpr h
  obtain ⟨_,q,u,k⟩ := correction i c l s a p d
  dsimp only
  rw [← signed_residual i A a c l,actual_euler,actual_euler]
  exact ⟨q,u,k,special i c l s a p d⟩

end
end EPI.Incidence.Coble.GeometricNef
