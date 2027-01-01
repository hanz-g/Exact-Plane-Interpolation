import EPI.SeamProjReciprocal

/-! The canonical isomorphism with Proj is over the ground field and transfers properness. -/
namespace EPI.Incidence.Coble.ProjCoordinates
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial HomogeneousLocalization
open scoped AlgebraicGeometry
open TauCeti.MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K]
theorem cartesian :
    IsPullback (LineScheme.pull (LineScheme.inc K)) (LineScheme.pull (LineScheme.opposite K))
      (standard K 0) (standard K 1) :=
  (IsOpenImmersion.isPullback _ _ _ _ (standard_glue K) (standard_overlap K)).flip

def canonical : LineScheme.line K ⟶ space K 1 :=
  pushout.desc (standard K 0) (standard K 1) (cartesian K).w

instance canonical_iso : IsIso (canonical K) :=
  Scheme.isIso_pushout_desc _ _ _ _ (cartesian K) (standard_top K)

theorem canonical_chart (i : Fin 2) :
    LineScheme.chart K i ≫ canonical K = standard K i := by
  fin_cases i
  · exact pushout.inl_desc _ _ _
  · exact pushout.inr_desc _ _ _

theorem canonical_ground : canonical K ≫ ground K 1 = LineScheme.base K := by
  apply pushout.hom_ext
  · change LineScheme.chart K 0 ≫ _ ≫ _ = LineScheme.chart K 0 ≫ _
    rw [← Category.assoc,canonical_chart,standard_base,LineScheme.chart_structure]
  · change LineScheme.chart K 1 ≫ _ ≫ _ = LineScheme.chart K 1 ≫ _
    rw [← Category.assoc,canonical_chart,standard_base,LineScheme.chart_structure]

def identify : Over.mk (LineScheme.base K) ≅ Over.mk (ground K 1) :=
  Over.isoMk (asIso (canonical K)) (canonical_ground K)

instance proper_line : IsProper (LineScheme.base K) := by
  rw [← canonical_ground]
  infer_instance

end
end EPI.Incidence.Coble.ProjCoordinates
