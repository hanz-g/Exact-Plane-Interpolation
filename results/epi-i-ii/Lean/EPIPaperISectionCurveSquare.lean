import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.Restriction
import EPIPaperISectionCurveConnected

/-! The surface self-intersection is the Euler degree of the actual normal bundle. -/
namespace EPI.Incidence.Coble.SectionCurve
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open EPI.Incidence.Coble.Copies (SpecOf)
open Scheme.IdealSheafData Scheme.Modules
open TauCeti.AlgebraicGeometry
open EPI.Incidence.Coble.Hypersurface (principal)
open EPI.Incidence.Coble.PlaneBase (ofRing)
universe u
variable {X Y : Scheme.{u}} {R S : Type u} [CommRing R] [CommRing S]


open EPI.ActualNormalConnecting
open TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Coble.CurveEuler (On HasGenus O)
variable {K : Type u} [Field K] [X.Over (Spec (.of K))]
variable {I : X.IdealSheafData} {a : ℤ} {b : ℕ}

open TauCeti.AlgebraicGeometry.Chow
variable [X.IsProjectiveOver K]

abbrev divisor (h : I.IsEffectiveCartier) : LineBundleClass X :=
  (LineBundleClass.mk h.toInvertibleSheaf)⁻¹

theorem square [IsIntegral I.subscheme]
    [SmoothOfRelativeDimension 1 (I.subscheme ↘ Spec (.of K))] (h : I.IsEffectiveCartier) :
    classIntersectionNumber K X (divisor h) (divisor h) =
      (normalLine h).eulerDegree K := by
  have := Scheme.IsProjectiveOver.of_isClosedImmersion K I.subschemeι
  have dim := (topologicalKrullDim_eq_of_smoothOfRelativeDimension
    (I.subscheme ↘ Spec (.of K)) (n:=1)).le
  have : RelativeDimensionLE 1 (I.subscheme ↘ Spec (.of K)) :=
    (relativeDimensionLE_iff_of_field _).mpr dim
  rw [divisor,classIntersectionNumber_inv_mk_toInvertibleSheaf K I h dim,
    LineBundleClass.intersectionNumber_def,← LineBundleClass.eulerDegree_mk K (normalLine h)]
  simp only [normalLine,← LineBundleClass.inv_mk,LineBundleClass.pullback_inv,
    LineBundleClass.pullback_mk]

end
end EPI.Incidence.Coble.SectionCurve
