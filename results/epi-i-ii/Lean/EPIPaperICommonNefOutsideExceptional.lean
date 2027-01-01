import EPIPaperICommonNefExceptionalClass

/-! The complement of the ordinary locus is exactly the union of the ten exceptional supports. -/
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
open RadialChart


include i in
theorem exceptional_locus {x : general v} (h : x ∉ Set.range (plain (coordsOf v))) :
    ∃ j, x ∈ (ExceptionalWeight.point (coordsOf v) j).support := by
  let d : Separated (coordsOf v) := separate i
  let N := chooseAll d
  obtain ⟨j,a,z,e⟩ := (covering d N x).resolve_left h
  have p : (plain (coordsOf v)).opensRange = (BlowCenter.exceptional (coordsOf v)).support.compl := by
    rw [plain_range,BlowCenter.exceptional,compl_support_comap]
  have k : x ∈ (BlowCenter.exceptional (coordsOf v)).support := by
    by_contra l
    exact h (show x ∈ (plain (coordsOf v)).opensRange from p.symm ▸ l)
  refine ⟨j,?_⟩
  have o : z ∈ ((ExceptionalWeight.point (coordsOf v) j).comap (entry d (N j) a)).support := by
    rw [ExceptionalWeight.same d,support_comap]
    change entry d (N j) a z ∈ (BlowCenter.exceptional (coordsOf v)).support
    rw [e]
    exact k
  rw [support_comap] at o
  rw [← e]
  exact o

end
end EPI.Incidence.Coble.GeometricNef
