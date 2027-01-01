import EPIActualWindowTest
import EPIUpstairsEvaluation

/-! Read a section on the actual order-m thickening of each radial exceptional chart. -/
namespace EPI.Incidence.Coble.Hartogs
open AlgebraicGeometry CategoryTheory Opposite
open EPI.Incidence.Marked hiding X
open ProjectiveMarks RadialChart TwoWeights Bridge ReesChange Smoothing
open BlowCenter EPIPaperI.CriticalProjectiveX0WeightFrame MvPolynomial EPIOneMarkedRees EPIShared.ActualAtSitesMatrix
open scoped AlgebraicGeometry
noncomputable section
set_option autoImplicit false
universe u
variable {R : Type u} [CommRing R] {W : Ten → Fin 2 → R} {j : Ten}
variable (d : Separated W) (L : ProjectiveMarks.Window W j) (i : Fin 2) (m : ℕ)

theorem test_comp {S T : Type u} [CommRing S] [CommRing T]
    (a : Bin R →+* S) (b : S →+* T) :
    Spec.map (CommRingCat.ofHom b) ≫ affineTest a = affineTest (b.comp a) := by
  rw [affineTest,← Category.assoc,← Spec.map_comp,← CommRingCat.ofHom_comp]

def sample : Copies.SpecOf (RingOf L i ⧸ thick L i m) ⟶ Surface W :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (thick L i m))) ≫ entry d L i

theorem sample_down : sample d L i m ≫ down W = affineTest (probe L i m) := by
  rw [sample,Category.assoc,entry_down]
  exact (congrArg (fun a => Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (thick L i m))) ≫ a)
    (test_comp (radial (W j) i) (restrictRing L i))).trans
    (test_comp _ (Ideal.Quotient.mk (thick L i m)))

theorem sample_zero {n : ℕ} (F : planeGrading R n) :
    (sample d L i m).pullbackSections (upstairs W n) ⊤ (raised W F) = 0 ↔
      probe L i m (value F) = 0 :=
  read_on_spec _ _ (sample_down d L i m) F

theorem sample_order {n : ℕ} {z : R × R} (e : W j = markCoordinate z) (F : planeGrading R n) :
    (sample d L i m).pullbackSections (upstairs W n) ⊤ (raised W F) = 0 ↔
      OnChart z i m (value F) :=
  (sample_zero d L i m F).trans (probe_iff L i e m _)

end
end EPI.Incidence.Coble.Hartogs
