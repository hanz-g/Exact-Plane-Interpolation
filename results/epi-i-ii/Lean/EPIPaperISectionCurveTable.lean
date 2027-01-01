import EPIPaperISectionCurveProperIntersection
import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.Adjunction
import EPIPaperISectionCurveCanonical

/-! The intersection table on a single smooth projective surface, with the canonical class defined by the determinant of differentials. -/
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

structure Table (K : Type u) [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {I J : X.IdealSheafData} (h : I.IsEffectiveCartier) (j : J.IsEffectiveCartier) : Prop where
  projective : X.IsProjectiveOver K
  smooth : SmoothOfRelativeDimension 2 (X ↘ Spec (.of K))
  fast_sq : haveI := projective
    classIntersectionNumber K X (divisor h) (divisor h) = -9
  fast_k : haveI := projective
    haveI := smooth
    classIntersectionNumber K X (divisor h) (canonical K X) = 11
  slow_sq : haveI := projective
    classIntersectionNumber K X (divisor j) (divisor j) = -1
  slow_k : haveI := projective
    haveI := smooth
    classIntersectionNumber K X (divisor j) (canonical K X) = 1
  cross : haveI := projective
    classIntersectionNumber K X (divisor h) (divisor j) = 1

theorem table {J : X.IdealSheafData}
    [X.IsProjectiveOver K] [SmoothOfRelativeDimension 2 (X ↘ Spec (.of K))]
    [IsIntegral I.subscheme] [IsIntegral J.subscheme]
    [SmoothOfRelativeDimension 1 (I.subscheme ↘ Spec (.of K))]
    [SmoothOfRelativeDimension 1 (J.subscheme ↘ Spec (.of K))]
    [GeometricallyConnected (I.subscheme ↘ Spec (.of K))]
    [GeometricallyConnected (J.subscheme ↘ Spec (.of K))]
    {t : SpecOf K ⟶ X} (u : t ≫ X ↘ Spec (.of K) = 𝟙 _) (e : I ⊔ J = t.ker)
    (h : I.IsEffectiveCartier) (j : J.IsEffectiveCartier)
    (g : HasGenus (I.subschemeι ≫ X ↘ Spec (.of K)) 2)
    (b : HasGenus (J.subschemeι ≫ X ↘ Spec (.of K)) 1)
    (d : (normalLine h).eulerDegree K = -9)
    (a : (normalLine j).eulerDegree K = -1) : Table K h j := by
  obtain ⟨p,q⟩ := adjunction_row h g d
  obtain ⟨r,s⟩ := adjunction_row j b a
  exact ⟨inferInstance,inferInstance,p,q,r,s,transverse h j u e⟩

end
end EPI.Incidence.Coble.SectionCurve
