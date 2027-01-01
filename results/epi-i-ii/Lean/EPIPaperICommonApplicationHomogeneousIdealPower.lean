import EPIPaperICommonApplicationPlaneSectionOnSextic

/-! Power of a homogeneous equation as equality of projective ideal sheaves -/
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

theorem principal_power (x : R) (n : ℕ) :
    principal (x ^ n) = (principal x) ^ n := by
  rw [principal,principal,← Ideal.span_singleton_pow]
  simp only [BlowCenter.sheaf,Ideal.map_pow,ofIdealTop_pow]

theorem ideal_power {r : ℕ} {F : MvPolynomial (Fin (r+1)) R} (p : F.IsHomogeneous d)
    (n : ℕ) {D : ℕ} (q : (F ^ n).IsHomogeneous D) :
    Hypersurface.ideal p ^ n = Hypersurface.ideal q := by
  apply Hypersurface.unique
  intro i
  rw [comap_pow,Hypersurface.restrict,Hypersurface.localIdeal,Hypersurface.localIdeal,
    Hypersurface.equation,Hypersurface.equation,map_pow,principal_power]

theorem binary_cartier {F : BinaryForm K d} (z : F.val ≠ 0) :
    (Hypersurface.ideal ((mem_homogeneousSubmodule _ _).mp F.property)).IsEffectiveCartier := by
  intro x
  obtain ⟨i,hi⟩ := TopologicalSpace.Opens.mem_iSup.mp ((binary_cover K).ge
    (TopologicalSpace.Opens.mem_top x))
  let k := ProjCoordinates.inclusion K i.down
  let V : (space K 1).affineOpens :=
    ⟨k ''ᵁ ⊤,(isAffineOpen_top _).image_of_isOpenImmersion k⟩
  have hV : V.val = patch (R:=K) i.down :=
    (k.image_top_eq_opensRange).trans (ProjCoordinates.inclusion_range K i.down)
  obtain ⟨p,a⟩ := actual_original_first_binary_homogeneous_chart_principal_regular K
    ((mem_homogeneousSubmodule _ _).mp F.property) z i.down
  exact ⟨V,hV.symm ▸ hi,_,a,p⟩

end
end EPI.Incidence.Coble.TwoWeights.Applications
