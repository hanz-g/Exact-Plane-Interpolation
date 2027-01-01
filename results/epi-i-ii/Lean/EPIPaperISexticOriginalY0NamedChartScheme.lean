import EPIPaperISexticOriginalY0NamedChartRing
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Maps

/-! The actual standard Y₀ open of the original Proj(T/J) is Spec of the original affine image
ring, with its actual map to the plane. This is a chart statement, not a schematic-image
identification for the global sextic morphism. -/
noncomputable section

namespace EPIPaperISexticProj
open CategoryTheory AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K]

abbrev LiteralSexticQuotientProj := Proj (literalSexticQuotientPiece K)

abbrev literalSexticQuotientY0Open : (LiteralSexticQuotientProj K).Opens :=
  Proj.basicOpen (literalSexticQuotientPiece K)
    (literalSexticGradedQuotientHom K (planeY K 0))

theorem quotientIrrelevant :
    HomogeneousIdeal.irrelevant (literalSexticQuotientPiece K) ≤
      (HomogeneousIdeal.irrelevant (planeGrade K)).map (literalSexticGradedQuotientHom K) :=
  HomogeneousIdeal.irrelevant_le_map_of_surjective (literalSexticGradedQuotientHom K)
    (literalSexticGradedQuotientHom_surjective K)

def literalSexticOriginalQuotientToPlane :
    LiteralSexticQuotientProj K ⟶ Proj (planeGrade K) :=
  Proj.map (literalSexticGradedQuotientHom K) (quotientIrrelevant K)

def literalSexticQuotientY0Native :
    (literalSexticQuotientY0Open K).toScheme ≅ Spec (CommRingCat.of (LiteralY0NamedChart K)) :=
  Proj.basicOpenIsoSpec (literalSexticQuotientPiece K)
    (literalSexticGradedQuotientHom K (planeY K 0))
    ((literalSexticGradedQuotientHom K).map_mem (planeY_grade K 0)) Nat.zero_lt_one

def literalSexticQuotientY0ChartIso :
    (literalSexticQuotientY0Open K).toScheme ≅ Spec (CommRingCat.of (AffineImageRing K)) :=
  literalSexticQuotientY0Native K ≪≫
    Scheme.Spec.mapIso ((literalY0AffineImageToNamedChart K).toCommRingCatIso).op

theorem literalSexticQuotientY0ChartIso_hom :
    (literalSexticQuotientY0ChartIso K).hom = (literalSexticQuotientY0Native K).hom ≫
      Spec.map (CommRingCat.ofHom (literalY0AffineImageToNamedChart K).toRingHom) :=
  rfl

theorem literalSexticQuotientY0ChartIso_inv :
    (literalSexticQuotientY0ChartIso K).inv =
      Spec.map (CommRingCat.ofHom (literalY0AffineImageToNamedChart K).symm.toRingHom) ≫
        (literalSexticQuotientY0Native K).inv :=
  rfl

/-- The actual standard affine chart on Proj(T/J) over the original plane chart. -/
theorem literalSexticQuotientY0Away_over_plane :
    Proj.awayι (literalSexticQuotientPiece K)
      (literalSexticGradedQuotientHom K (planeY K 0))
      ((literalSexticGradedQuotientHom K).map_mem (planeY_grade K 0)) Nat.zero_lt_one ≫
        literalSexticOriginalQuotientToPlane K =
      Spec.map (CommRingCat.ofHom (literalY0GradedAway K)) ≫
        Proj.awayι (planeGrade K) (planeY K 0) (planeY_grade K 0) Nat.zero_lt_one :=
  Proj.awayι_comp_map (literalSexticGradedQuotientHom K) (quotientIrrelevant K)
    Nat.zero_lt_one (planeY K 0) (planeY_grade K 0)

theorem literalSexticQuotientY0_preimage :
    (literalSexticOriginalQuotientToPlane K) ⁻¹ᵁ (Proj.basicOpen (planeGrade K) (planeY K 0)) =
      literalSexticQuotientY0Open K :=
  Proj.map_preimage_basicOpen (literalSexticGradedQuotientHom K) (quotientIrrelevant K) (planeY K 0)

end EPIPaperISexticProj
