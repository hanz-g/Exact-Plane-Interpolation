import EPIPaperICommonNefHorizonIntegral

/-! On the line at infinity no correction from a marked center is necessary. -/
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

open ProjCoordinates (graded lin inclusion space)
open PlaneOverlap (axis)
open Saturation
open MvPolynomial hiding X
open JacobianOpen
open RadialChart
variable {W : Ten → Fin 2 → K}


theorem horizon_front (K : Type u) [Field K] :
    (horizon K).comap (front K) = ⊤ := by
  rw [comap_eq_top_iff,horizon_compl,Scheme.Hom.preimage_opensRange]

theorem untouched (d : Separated W) {J : (ProjectiveMarks.Plane K).IdealSheafData}
    (h : J.comap (front K) = ⊤) :
    StrictCurve.transform W J = J.comap (down W) := by
  apply ExceptionalWeight.compare d
  · rw [StrictCurve.on_plain,← comap_comp,plain_down]
  intro j L k
  have a : (J.comap (down W)).comap (entry d L k) = ⊤ := by
    rw [← comap_comp,entry_down,comap_comp,comap_comp,h,comap_top,comap_top]
  rw [a]
  apply top_unique
  rw [← a,StrictCurve.closure]
  exact (map_gc _).monotone_l ((map_gc _).le_u_l _)

theorem horizon_up (d : Separated W) :
    StrictCurve.transform W (horizon K) = (horizon K).comap (down W) :=
  untouched d (horizon_front K)

end
end EPI.Incidence.Coble.GeometricNef
