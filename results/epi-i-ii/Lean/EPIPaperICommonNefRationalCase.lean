import EPIPaperICommonNefMinusOneSpecial

/-! In the split rational case the whole correction is triangular, as in the opening paragraph. -/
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

theorem genus_zero (r : C.subscheme ≅ projectiveLine K)
    [r.hom.IsOver (Spec (.of K))] : curveGenus K C.subscheme = 0 := by
  have : (general v).IsProjectiveOver K := projective (coordsOf v)
  let _ : C.subschemeι.IsOver (Spec (.of K)) := ⟨rfl⟩
  have := Scheme.IsProjectiveOver.of_isClosedImmersion K C.subschemeι
  have := finite_cohomology_of_isProper K (InvertibleSheaf.trivial C.subscheme).obj 1
  exact (TauCeti.AlgebraicGeometry.genus_eq_of_isIso K r.hom).trans
    (TauCeti.AlgebraicGeometry.projectiveLine.genus_eq_zero K)

theorem rational_case [IsAlgClosed K] [Infinite K] [IsIntegral C.subscheme]
    (c : C.IsEffectiveCartier) (e : divisor c = signed i B) (s : Coble.norm B = -1)
    (r : C.subscheme ≅ projectiveLine K) [r.hom.IsOver (Spec (.of K))]
    (a : ℕ) (p : pair A B = -(a : ℤ)) (h : Effective v A) :
    Effective v (A-a • B) ∧
    betti K (signed i (A-a • B)) 0 = betti K (signed i A) 0 ∧
    TwoWeights.euler (A-a • B) = TwoWeights.euler A + a.choose 2 ∧
    betti K (signed i A) 1 = betti K (signed i (A-a • B)) 1 + a.choose 2 := by
  simpa only [penalty,genus_zero r,mul_zero,add_zero] using correction i c e s a p h

end
end EPI.Incidence.Coble.GeometricNef
