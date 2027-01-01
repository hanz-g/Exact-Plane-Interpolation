import EPIPaperICommonNefGenusTerm

/-! The signed residual correction equals the arithmetic genus, also for integral singular curves. -/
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

theorem algClosed_genus [IsAlgClosed K] {Y : Scheme.{u}} [Y.Over (Spec (.of K))]
    [IsProper (Y ↘ Spec (.of K))] [IsIntegral Y] :
    LineBundleClass.eulerCharBelow K (1 : LineBundleClass Y) 2 =
      1 - (curveGenus K Y : ℤ) := by
  have := finite_cohomology_of_isProper K (InvertibleSheaf.trivial Y).obj 1
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace (Y ↘ Spec (.of K))
  obtain ⟨x,_,hx⟩ := (isClosed_univ (X:=Y)).exists_closed_singleton Set.univ_nonempty
  rw [← LineBundleClass.mk_trivial,LineBundleClass.eulerCharBelow_mk]
  exact TauCeti.AlgebraicGeometry.eulerCharBelow_trivial_eq_one_sub_genus K
    (pointOfClosedPoint_comp (Y ↘ Spec (.of K)) x hx)

theorem adjunction [IsAlgClosed K] [IsIntegral C.subscheme] (c : C.IsEffectiveCartier)
    (e : divisor c = signed i B) :
    TwoWeights.euler (-B) = (curveGenus K C.subscheme : ℤ) := by
  have : (general v).IsProjectiveOver K := projective (coordsOf v)
  let _ : C.subschemeι.IsOver (Spec (.of K)) := ⟨rfl⟩
  have := Scheme.IsProjectiveOver.of_isClosedImmersion K C.subschemeι
  exact sub_right_injective ((curve_euler i c e).symm.trans algClosed_genus)

end
end EPI.Incidence.Coble.GeometricNef
