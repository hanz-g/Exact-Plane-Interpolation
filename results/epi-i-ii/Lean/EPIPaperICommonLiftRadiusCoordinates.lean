import EPIPaperICommonLiftAffineImage

/-! The entire affine chart maps into the front chart. Read polynomial coefficients and base parameters there. -/
namespace EPI.Incidence.Coble.TwoWeights.Lift
noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Marked hiding X
open ProjectiveMarks BlowCenter Hartogs BinaryFrame Bridge
open EPIPaperI.CriticalProjectiveX0WeightFrame
open EPIPaperI.CriticalProperRelativeTwistFrame
open EPIPaperI.CriticalOriginalProperAmbientH0FatPointJets
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix
open Proj.twistingSheaf
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable {R : Type u} [CommRing R] {d : ℕ}


open Copies (SpecOf)
open EPIPaperI.CriticalActualRelativeReesSecondProjectiveFrame
open RadialChart (radius restrictRing RingOf)
variable {b : Ten → R × R} {j : Ten}
 (h : Separated (coordinates b)) (L : ProjectiveMarks.Window (coordinates b) j) (i : Fin 2)


abbrev disc := locus (RadialChart.entry h L i)

theorem in_front : (disc h L i).val ≤ down (coordinates b) ⁻¹ᵁ face R 0 :=
  image_open (RadialChart.entry h L i) (down (coordinates b)) (by
    rw [entry_test]
    exact top_le_projectiveViaXZero_preimage (Spec.map (CommRingCat.ofHom (radialRead L i))))

def radiusRing : Bin R →+* Γ(Surface (coordinates b),(disc h L i).val) :=
  (writeRing (RadialChart.entry h L i)).toRingHom.comp (restrictRing L i)

theorem affine_radial (p : Bin R) :
    affineRing (down (coordinates b)) (in_front h L i) p =
      radiusRing h L i (moving (b j) i p) :=
  affine_value (RadialChart.entry h L i) (down (coordinates b)) (radialRead L i) (entry_test h L i)
    (in_front h L i) p

theorem base_affine {X : Scheme.{u}} {S : Type u} [CommRing S] (l : SpecOf S ⟶ X)
    [IsOpenImmersion l] (m : X ⟶ SpecOf R) (σ : R →+* S)
    (e : l ≫ m = PlaneBase.ofRing σ) (r : R) :
    baseMap (locus l).val.leTop (Hartogs.scalar _ m r) = writeRing l (σ r) := by
  have k : l ≫ m = (𝟙 (SpecOf S)) ≫ PlaneBase.ofRing σ := by rwa [Category.id_comp]
  have t := scalar_res σ l m (𝟙 (SpecOf S)) k r
  apply coord_injective l
  exact (cut_before l (full l) (locus l).val.leTop le_top (Hartogs.scalar _ m r)).trans
    ((ConcreteCategory.congr_hom l.appLE_eq_app _).trans (t.trans (write_read l (σ r)).symm))

theorem base_radial (r : R) :
    baseMap (disc h L i).val.leTop (Hartogs.scalar _ (BlowCenter.family (coordinates b)) r) =
      radiusRing h L i (MvPolynomial.C r) := by
  let σ := (restrictRing L i).comp (algebraMap R (Bin R))
  have d : RadialChart.entry h L i ≫ BlowCenter.family (coordinates b) = PlaneBase.ofRing σ := by
    refine (RadialChart.entry_family h L i).trans ?_
    rw [RadialChart.within,Copies.projection,← Spec.map_comp,← CommRingCat.ofHom_comp]
  exact base_affine (RadialChart.entry h L i) (BlowCenter.family (coordinates b)) σ d r

end
end EPI.Incidence.Coble.TwoWeights.Lift
