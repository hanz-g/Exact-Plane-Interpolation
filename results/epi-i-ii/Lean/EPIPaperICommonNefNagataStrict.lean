import EPIPaperICommonNefFormAndLattice

/-! For a simultaneous minimum, nefness of the equal ray forces strict intersections on the actual surface. -/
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

open IntegralFiber
open Copies (SpecOf)
variable {f : Bin K} {A : Div}
variable {B : (general v).IdealSheafData} [IsIntegral B.subscheme]
open EPI.Ten.Nagata
variable {d : ℝ}


theorem strict_nagata [Infinite K] (g : EPI.Ten.VeryGeneral v) (h : Cofinal) :
    Strict g.inj (Real.sqrt 10) (fun _ => 1) :=
  geometric_strict g.inj (real_strict h g)

theorem strict_of_nagata [Infinite K] (g : EPI.Ten.VeryGeneral v)
    (h : (Real.sqrt 10,fun _ => 1) ∈ cone K (ten g.inj)) :
    Strict g.inj (Real.sqrt 10) (fun _ => 1) :=
  strict_nagata g ((geometric_nagata_iff g).mp h)

theorem strict_of_asymptotic [Infinite K] (g : EPI.Ten.VeryGeneral v) (M : ℕ)
    (a : ∀ m ≥ M, ∀ t : ℕ, genericDim (EPI.TenSmall.orders m) (t+1) = (EPI.Sextic.χ t m).toNat) :
    Strict g.inj (Real.sqrt 10) (fun _ => 1) :=
  strict_nagata g (cofinal_of_asymptotic M a)

end
end EPI.Incidence.Coble.GeometricNef
