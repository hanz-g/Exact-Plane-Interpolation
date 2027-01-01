import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.Adjunction
import EPIPaperISectionCurveSquare

/-! Each row of the intersection table is determined by the curve genus and the normal Euler degree. -/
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
variable [X.IsProjectiveOver K] [SmoothOfRelativeDimension 2 (X ↘ Spec (.of K))]

abbrev canonical (K : Type u) [Field K] (X : Scheme.{u}) [X.Over (Spec (.of K))]
    [SmoothOfRelativeDimension 2 (X ↘ Spec (.of K))] : LineBundleClass X :=
  haveI := SmoothOfRelativeDimension.smooth 2 (X ↘ Spec (.of K))
  LineBundleClass.mk (FiniteLocallyFreeSheaf.det
    (FiniteLocallyFreeSheaf.relativeDifferentials K X))

theorem adjunction_row [IsIntegral I.subscheme]
    [SmoothOfRelativeDimension 1 (I.subscheme ↘ Spec (.of K))]
    [GeometricallyConnected (I.subscheme ↘ Spec (.of K))]
    (h : I.IsEffectiveCartier) (g : HasGenus (I.subschemeι ≫ X ↘ Spec (.of K)) b)
    (d : (normalLine h).eulerDegree K = a) :
    classIntersectionNumber K X (divisor h) (divisor h) = a ∧
    classIntersectionNumber K X (divisor h) (canonical K X) = 2 * b - 2 - a := by
  obtain ⟨fd,hg⟩ := g
  have v := (square (K:=K) h).trans d
  refine ⟨v,?_⟩
  have q : 2 * (I.subscheme.genus K (_fd:=fd) : ℤ) - 2 =
      classIntersectionNumber K X (divisor h) (divisor h) +
      classIntersectionNumber K X (divisor h) (canonical K X) :=
    h.two_mul_genus_sub_two_eq_classIntersectionNumber (k:=K)
  rw [v,hg] at q
  omega

end
end EPI.Incidence.Coble.SectionCurve
