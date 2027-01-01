import EPIPaperISectionCurveTrace
import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.ProperIntersection
import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.Restriction
import EPIPaperISectionCurveSquare

/-! A single rational intersection gives surface pairing one over any ground field. -/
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

theorem transverse {J : X.IdealSheafData} [Nonempty J.subscheme]
    [SmoothOfRelativeDimension 1 (J.subscheme ↘ Spec (.of K))]
    (hI : I.IsEffectiveCartier) (hJ : J.IsEffectiveCartier)
    {t : SpecOf K ⟶ X} (u : t ≫ X ↘ Spec (.of K) = 𝟙 _) (e : I ⊔ J = t.ker) :
    classIntersectionNumber K X (divisor hI) (divisor hJ) = 1 := by
  have := Scheme.IsProjectiveOver.of_isClosedImmersion K J.subschemeι
  obtain ⟨s,hs,w⟩ := trace_section e
  have a : s ≫ J.subscheme ↘ Spec (.of K) = 𝟙 _ := by
    rw [over_eq_subschemeι_comp,← Category.assoc,hs,u]
  have := s.isClosedImmersion_of_comp_eq_id a
  have r : (I.comap J.subschemeι).IsEffectiveCartier := by
    rw [w]
    exact Scheme.Hom.isEffectiveCartier_ker_of_comp_eq_id s a ⊤ (Set.subset_univ _)
  have dim := (topologicalKrullDim_eq_of_smoothOfRelativeDimension
    (J.subscheme ↘ Spec (.of K)) (n:=1)).le
  rw [divisor,divisor,classIntersectionNumber_inv_mk_toInvertibleSheaf_eq_finrank_comap_subschemeι
    K hI hJ dim r default,w,over_eq_subschemeι_comp,Scheme.Hom.finrank_ker_comp_eq_one_of_comp_eq_id s a]
  simp

end
end EPI.Incidence.Coble.SectionCurve
