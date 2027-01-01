import EPIPaperICommonNefHorizonUp

/-! The total transform of the horizon is a Cartier divisor of marked class H. -/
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
open EPIPaperI.CriticalOriginalProperAmbientH0FatPointJets


theorem signed_plane : signed i Coble.plane = mk (SectionCurve.total v 1) := by
  have q : Nonnegative Coble.plane := ⟨by decide,fun _ => le_rfl⟩
  have a := strict_zero i
  rw [SectionCurve.strictClass,show (0:Div).1.toNat = 0 by rfl,total_zero,one_mul] at a
  rw [signed_of_nonneg i q,SectionCurve.strictClass]
  exact (congrArg (mk (SectionCurve.total v 1) * ·) a).trans (mul_one _)

include i in
theorem xzero_raised :
    raised (coordsOf v) (xzero K) ≠ 0 := by
  intro h
  have e : xzero K = 0 := by
    apply (raised_bijective (W:=coordsOf v) (separate i) 1).injective
    rw [h,raised,map_zero,map_zero]
    rfl
  exact MvPolynomial.X_ne_zero (R:=K) (0:Fin 3) (congrArg Subtype.val e)

theorem horizon_class :
    ∃ c : ((horizon K).comap (down (coordsOf v))).IsEffectiveCartier,
      divisor c = signed i Coble.plane := by
  have : IsIntegral (Surface (coordsOf v)) := integral (separate i)
  obtain ⟨c,h⟩ := ((SectionCurve.total v 1).exists_ne_zero_zeroIdealSheaf_eq_iff
    ((horizon K).comap (down (coordsOf v)))).mp
    ⟨_,xzero_raised i,SectionCurve.total_ideal (xzero K) (down (coordsOf v))⟩
  exact ⟨c,by rw [divisor,h,inv_inv,signed_plane]⟩

end
end EPI.Incidence.Coble.GeometricNef
