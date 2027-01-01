import EPIPaperICommonApplicationCommonBinaryPresentation
import EPIPaperIModifiedLine

/-! The first coordinate is a unit on every marked section and commutes with base change -/
namespace EPI.Incidence.Coble.TwoWeights.Applications
noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf LineBundleClass)
open TauCeti.AlgebraicGeometry.LineBundleClass
open EPI.Incidence.Coble.ProjCoordinates (space graded lin inclusion dehom affineRead)
open EPI.Incidence.Coble.SectionCurve (form twist patch fraction)
open EPI.Incidence.Coble.PlaneBase (ofRing)
open EPI.CobleOppositeRuling
open Proj.twistingSheaf BinaryFrame
open EPI.Incidence.Coble.FirstNormalNativeConductor
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 2100] Field.toCommRing
universe u
variable {K : Type u} [Field K] {d : ℕ}
open SectionCurve (read_fraction parameter parameter_over)
open ProjCoordinates (single standard)
open EPI.Incidence.Coble.PlaneBlowup (ray)
open EPI.Incidence.Coble.Copies (SpecOf)

open EPI.Incidence.Coble.MarkLine (rationalAt valueAt)
open MvPolynomial

open scoped Matrix
open EPI.Elliptic.MarkedCubic (value)

open EPI.Incidence.Marked (FieldOfDefinition point)
open Branch
attribute [local instance] oldProjectiveOver
variable (e : FieldOfDefinition →+* K)

open EPI.Elliptic.MarkedCubic (oldJet)

open EPI.Incidence.Coble.SlowContacts (endVector)


open EPI.Incidence.Marked (opens)

open EPI.ProjNegativeHomogeneousMultiplication EPI.ProjHomogeneousSectionFrame
open EPI.Incidence.Image (vanishAt vanishing wedge)
open EPI.Incidence.Image (linear_vanish)
open MonoidalCategory

open EPI.Incidence.Coble.FirstNormalNativeLine
open HomogeneousLocalization
open EPI.Incidence.Coble.FastCurve (indexOf)

open Hypersurface (principal ideal)
open SectionCurve (Oplus)
open Scheme.IdealSheafData
open ProjectiveMarks BlowCenter
variable {R : Type u} [CommRing R]

open EPI.Incidence.Coble.NormalBase (pair_deg pair_ne)
open EPI.Elliptic.MarkedCubic (pair_value_ne plane_value_ne)
open EPI.Incidence.Marked hiding X
open BlowBase

theorem front_section (w : Fin 2 → R) :
    (frontIdeal R).comap (markedPoint w) = ⊤ := by
  rw [markedPoint,front,frontIdeal,SectionCurve.zero_ideal,comap_comp,
    Hypersurface.restrict,Hypersurface.localIdeal,Hypersurface.equation]
  rw [show (frontPoly R).val = MvPolynomial.X 0 from rfl,
    ProjCoordinates.dehom_pivot,ModifiedCentre.unit_ideal isUnit_one,comap_top]

theorem front_away (w : Ten → Fin 2 → R) (i : Ten) :
    (frontIdeal R).comap (down w) ⊔ ExceptionalWeight.point w i = ⊤ := by
  have p := (ModifiedCentre.misses_iff _ _).mpr (front_section (w i))
  rw [ExceptionalWeight.point,← comap_sup,p,comap_top]

theorem front_change {S : Type u} [CommRing S] (σ : R →+* S) :
    (frontIdeal R).comap (planeMap σ) = frontIdeal S := by
  rw [frontIdeal,frontIdeal,SectionCurve.zero_ideal,SectionCurve.zero_ideal,
    planeMap,Hypersurface.under_base]
  have h : MvPolynomial.map σ (frontPoly R).val = (frontPoly S).val := map_X σ 0
  congr 1

end
end EPI.Incidence.Coble.TwoWeights.Applications
