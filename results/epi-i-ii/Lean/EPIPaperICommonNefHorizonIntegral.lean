import EPIPaperICommonNefHorizon

/-! The coordinate horizon is integral and its complement is precisely the marked affine plane. -/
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


theorem horizon_chart (K : Type u) [Field K] (j : PlaneOverlap.Patch) :
    (horizon K).comap (inclusion K (axis j)) =
      Hypersurface.principal (PlaneOverlap.coordinate j (0:Fin 3)) := by
  rw [horizon,Hypersurface.restrict,Hypersurface.localIdeal,MovingForm.same_read]
  exact congrArg Hypersurface.principal (PlaneOverlap.dehom_X j 0)

theorem horizon_integral (K : Type u) [Field K] : IsIntegral (horizon K).subscheme := by
  let f : Bin K := MvPolynomial.X 0
  have g : Prime f := prime_X
  have : IsDomain (CoordinateRing f) :=
    (Ideal.Quotient.isDomain_iff_prime _).mpr ((Ideal.span_singleton_prime g.ne_zero).mpr g)
  have p : horizon K = (JacobianOpen.cut f ≫ inclusion K (axis .middle)).ker := by
    calc
      _ = close (horizon K) (inclusion K (axis .middle)).opensRange := (close_middle K).symm
      _ = _ := by
        rw [Saturation.along,horizon_chart]
        change (Hypersurface.principal f).map _ = _
        rw [cut_ideal,Scheme.Hom.ker_comp]
  rw [p]
  exact Scheme.Hom.isIntegral_image _

theorem horizon_compl (K : Type u) [Field K] :
    (horizon K).support.compl = (front K).opensRange := by
  apply TopologicalSpace.Opens.ext
  apply Set.ext
  intro x
  obtain ⟨j,t,rfl⟩ := ProjCoordinates.covered x
  obtain ⟨k,rfl⟩ := RelativeCurve.axis_surjective j
  change t ∈ inclusion K (axis k) ⁻¹ᵁ (horizon K).support.compl ↔
    t ∈ inclusion K (axis k) ⁻¹ᵁ (inclusion K (0:Fin 3)).opensRange
  rw [← compl_support_comap,horizon_chart,open_spec,ProjCoordinates.preimage,MovingForm.same_coords]

end
end EPI.Incidence.Coble.GeometricNef
