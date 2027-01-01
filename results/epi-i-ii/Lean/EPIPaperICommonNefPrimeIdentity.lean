import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.GenericPoint
import EPIPaperICommonNefNagataOnTen

/-! A prime divisor is determined as a closed scheme by a single codimension-one point. -/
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


abbrev point (I : X.IdealSheafData) [IsIntegral I.subscheme] :=
  I.subschemeι (genericPoint I.subscheme)

theorem prime_identity [IsLocallyNoetherian X] [IsIntegral I.subscheme] [IsIntegral J.subscheme]
    (h : I.IsEffectiveCartier) (g : J.IsEffectiveCartier) (e : point I ∈ J.support) :
    I = J := by
  have y := (g.mem_support_iff_eq_subschemeι_genericPoint h.coheight_subschemeι_genericPoint).mp e
  exact I.vanishingIdeal_closure_subschemeι_genericPoint.symm.trans
    (by rw [y,J.vanishingIdeal_closure_subschemeι_genericPoint])

theorem actual_multiplicities (v : Ten → K × K) {f : Bin K} (h : f ≠ 0) :
    ∃ a : Div, Actual v a f := by
  choose m k using fun i => exact_exists (v i) h
  refine ⟨coords f.totalDegree m,h,rfl,fun _ => Int.natCast_nonneg _,?_⟩
  rw [orders]
  exact k

end
end EPI.Incidence.Coble.GeometricNef
