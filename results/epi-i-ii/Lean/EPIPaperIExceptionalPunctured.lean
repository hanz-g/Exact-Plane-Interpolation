import EPIPaperIDirectionsInModel
import EPIPaperIAxisSpecialization

/-! The overlap on an actual exceptional divisor is the punctured affine line. -/
namespace EPI.Incidence.Coble.MarkLine
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open Scheme.IdealSheafData
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Image EPIOneMarkedRees
open EPI.Incidence.Coble.Copies EPI.Incidence.Coble.BlowCenter
open EPI.Incidence.Coble.BlowBase EPI.Incidence.Coble.LocalDisk
open EPI.Incidence.Coble.RelativeCurve EPI.Incidence.Coble.Bridge EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.ProjectiveMarks EPI.Incidence.Coble.ValuedArc
open EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.ActualSecondGeometry
universe u
variable {K : Type u} [Field K]

open EPI.Incidence.Coble.ExceptionalWeight EPI.Incidence.Coble.ExceptionalLine
open EPI.Incidence.Coble.RadialChart EPI.Incidence.Coble.PlaneBlowup
open MvPolynomial
attribute [local instance 2100] Field.toCommRing
variable {U : Ten → Fin 2 → K} {j : Ten}
variable (d : Separated U) (L : ProjectiveMarks.Window U j) (i : Fin 2)

open EPI.Incidence.Coble.ProjCoordinates (single single_X)
open EPI.Incidence.Coble.LineScheme (pull opposite)

def affinePart : SpecOf (Polynomial K) ⟶ Curve U j :=
  pull (single K).toAlgHom ≫ patch d L i

instance affinePart_open : IsOpenImmersion (affinePart d L i) := by
  unfold affinePart
  infer_instance

theorem transition :
    pull (LineScheme.inc K) ≫ affinePart d L 0 =
      pull (opposite K) ≫ affinePart d L 1 := by
  unfold affinePart
  rw [← Category.assoc,← Category.assoc,key,edge,edge]
  have v : LineScheme.inc K Polynomial.X * opposite K Polynomial.X = 1 := by
    rw [LineScheme.opposite_X,LineScheme.inverse]
  simpa only [Category.assoc] using reciprocal _ _ v

theorem parameter_open (K : Type u) [Field K] :
    (pull (single K).toAlgHom ≫ zeroLine K ≫ RadialChart.chart K 0) ⁻¹ᵁ
      (RadialChart.chart K 1).opensRange = (pull (LineScheme.inc K)).opensRange := by
  have t : (pull (LineScheme.inc K)).opensRange =
      PrimeSpectrum.basicOpen (Polynomial.X : Polynomial K) :=
    Scheme.Hom.opensRange_localizationAway (R:=CommRingCat.of (Polynomial K)) Polynomial.X
  rw [t,Scheme.Hom.comp_preimage,Scheme.Hom.comp_preimage,overlap,zeroLine,
    SpecMap_preimage_basicOpen]
  ext x
  change single K (ExceptionalLine.cut K (X 1)) ∉ x.asIdeal ↔ _
  rw [cut_one,single_X]
  rfl

theorem punctured :
    affinePart d L 0 ⁻¹ᵁ (affinePart d L 1).opensRange = (pull (LineScheme.inc K)).opensRange := by
  ext x
  constructor
  · rintro ⟨y,b⟩
    rw [← parameter_open]
    have h := (point_eq d L ((pull (single K).toAlgHom) x) ((pull (single K).toAlgHom) y)).mp b.symm
    exact ⟨zeroLine K (pull (single K).toAlgHom y),h.symm⟩
  rintro ⟨y,rfl⟩
  refine ⟨pull (opposite K) y,?_⟩
  rw [← Scheme.Hom.comp_apply,← Scheme.Hom.comp_apply,transition]

theorem square_affine : IsPullback (pull (LineScheme.inc K)) (pull (opposite K))
    (affinePart d L 0) (affinePart d L 1) :=
  (IsOpenImmersion.isPullback _ _ _ _ (transition d L) (punctured d L)).flip

end
end EPI.Incidence.Coble.MarkLine
