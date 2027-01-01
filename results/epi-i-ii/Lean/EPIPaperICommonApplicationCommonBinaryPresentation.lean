import EPIPaperICommonApplicationCubeOfMark

/-! A nonzero equation on the binary normalization fixes the pulled Cartier map -/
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

theorem present_binary {X₀ : Scheme.{u}} {q : space K 1 ⟶ X₀}
    {I : X₀.IdealSheafData} (c : I.IsEffectiveCartier)
    {F : BinaryForm K d} (z : F.val ≠ 0)
    (h : I.comap q = Hypersurface.ideal ((mem_homogeneousSubmodule _ _).mp F.property)) :
    Presents q I (binaryCut F) := by
  obtain ⟨u,w⟩ := actual_original_first_binary_homogeneous_ideal_is_negative_twist K
    ((mem_homogeneousSubmodule _ _).mp F.property) z
  exact Presents.of_eq c h (binary_cartier z) u w

end
end EPI.Incidence.Coble.TwoWeights.Applications
