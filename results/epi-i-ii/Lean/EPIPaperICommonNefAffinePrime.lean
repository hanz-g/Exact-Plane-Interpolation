import Mathlib.RingTheory.Ideal.UFD
import EPIPaperICommonNefPrimeIdentity

/-! In a plane chart, a codimension-one point has a prime affine equation. -/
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


theorem affine_prime (x : SpecOf (Bin K)) (h : coheight x = 1) :
    ∃ (f : Bin K) (p : Prime f), x = primePoint p := by
  have w : x.asIdeal.height = 1 := (idealHeight_eq_coheight (.of (Bin K)) x).trans h
  have : x.asIdeal.IsPrime := x.isPrime
  have ne := x.asIdeal.ne_bot_of_height_eq_one w
  obtain ⟨f,m,r⟩ := Ideal.IsPrime.exists_mem_prime_of_ne_bot x.isPrime ne
  exact ⟨f,r,PrimeSpectrum.ext (x.asIdeal.eq_span_singleton_of_height_eq_one w m r)⟩

theorem across {Y Z : Scheme.{u}} (a : Z ⟶ X) (b : Z ⟶ Y)
    [IsOpenImmersion a] [IsOpenImmersion b] (z : Z) (h : coheight (a z) = 1) :
    coheight (b z) = 1 :=
  (coheight_eq_of_isOpenImmersion (x:=z) b).trans
    ((coheight_eq_of_isOpenImmersion (x:=z) a).symm.trans h)

theorem coheight_down (z : outside (coordsOf v))
    (h : coheight (plain (coordsOf v) z) = 1) :
    coheight ((outside (coordsOf v)).ι z) = 1 :=
  across (plain (coordsOf v)) (outside (coordsOf v)).ι z h

theorem on_front (y : ProjectiveMarks.Plane K) (h : coheight y = 1)
    (l : y ∈ Set.range (front K)) :
    ∃ (f : Bin K) (p : Prime f), y = front K (primePoint p) := by
  obtain ⟨x,rfl⟩ := l
  obtain ⟨f,p,e⟩ := affine_prime x
    ((coheight_eq_of_isOpenImmersion (x:=x) (front K)).symm.trans h)
  exact ⟨f,p,congrArg (front K) e⟩

end
end EPI.Incidence.Coble.GeometricNef
