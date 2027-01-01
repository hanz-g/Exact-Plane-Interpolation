import EPIPaperICommonLatticeDifference

/-! The full intersection formula in the effective-coordinate cone of the marked plane, for arbitrary distinct points. -/
namespace EPI.Incidence.Coble.TwoWeights.Lattice
noncomputable section
set_option autoImplicit false
open EPI.Incidence.Marked hiding X
open BiranII EPIShared.ActualAtSitesMatrix
open EPI.Incidence.Coble.Normal Cusp
variable {A B D : Div}

open AlgebraicGeometry CategoryTheory MonoidalCategory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualNormalConnecting
open EPIPaperI.CriticalProjectiveX0WeightFrame EPIOneMarkedRees
open ProjectiveMarks BlowCenter CentreCohomology Hartogs
open TauCeti.AlgebraicGeometry (InvertibleSheaf LineBundleClass)
open scoped AlgebraicGeometry
attribute [local instance] Hartogs.over
universe u
variable {K : Type u} [Field K] {v : Ten → K × K} (i : Function.Injective v)
open BlowBase
open EPI.Incidence.Coble.SectionCurve (total Oplus strictClass)
open TauCeti.AlgebraicGeometry.LineBundleClass (mk mk_eq_mk_iff mk_toInvertibleSheaf_mul)
open TauCeti.AlgebraicGeometry.Chow
attribute [local instance] MvPolynomial.gradedAlgebra

theorem intersection (p : Nonnegative A) (q : Nonnegative B) :
    classIntersectionNumber K (general v) (strictClass i A) (strictClass i B) = pair A B := by
  let d : Separated (coordsOf v) := separate i
  have : (general v).IsProjectiveOver K := projective (coordsOf v)
  have : IsIntegral (general v) := integral d
  have : SmoothOfRelativeDimension 2 (general v ↘ Spec (.of K)) := RadialChart.surface_smooth d
  obtain ⟨T,h,o,w,r,y⟩ := corners v p q
  rw [← difference K (strictClass i T),← strict_add i p q,← strict_add i h (p.add q),
    ← strict_add i h p,← strict_add i h q,
    effective_class i (h.add (p.add q)) y,effective_class i (h.add p) w,
    effective_class i (h.add q) r,effective_class i h o,four p q h]

end
end EPI.Incidence.Coble.TwoWeights.Lattice
