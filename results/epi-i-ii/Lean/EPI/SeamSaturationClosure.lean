import EPI.SeamSaturationCancellation

/-! Computing schematic closure by localization, and restriction of the calculation to flat charts. -/
namespace EPI.Incidence.Coble.Saturation
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial HomogeneousLocalization
open scoped AlgebraicGeometry
open TauCeti.MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
open EPI.Incidence.Coble.Hypersurface
open EPI.Incidence.Coble.Copies (SpecOf)
open AlgebraicGeometry.Scheme.IdealSheafData
open EPI.Incidence.Coble.BlowCenter (sheaf pull_spec)
variable {R S : Type u} [CommRing R] [CommRing S] {a b : R} {n : ℕ}
variable {X Y Z : Scheme.{u}}

def close (I : X.IdealSheafData) (U : X.Opens) := (I.comap U.ι).map U.ι

theorem refine_open (I : X.IdealSheafData) (f : Y ⟶ X) (g : Z ⟶ X)
    (e : Z ⟶ Y) (p : e ≫ f = g) : (I.comap f).map f ≤ (I.comap g).map g := by
  rw [le_map_iff_comap_le,← p,comap_comp,comap_comp]
  exact comap_mono e (comap_map_le _ _)

theorem along (I : X.IdealSheafData) (f : Y ⟶ X) [IsOpenImmersion f] :
    close I f.opensRange = (I.comap f).map f :=
  le_antisymm (refine_open I _ _ f.isoOpensRange.hom f.isoOpensRange_hom_ι)
    (refine_open I _ _ f.isoOpensRange.inv f.isoOpensRange_inv_comp)

theorem principal_closure (t : Cancels a b) (n : ℕ) :
    close (principal (a ^ n * b)) (principal a).support.compl = principal b := by
  let φ := algebraMap R (Localization.Away a)
  let f := Spec.map (CommRingCat.ofHom φ)
  have r : f.opensRange = (principal a).support.compl :=
    (Scheme.Hom.opensRange_localizationAway (R:=CommRingCat.of R) a).trans (open_spec a).symm
  rw [← r,along,principal,pull_spec,push,localized t]
  rfl

theorem flat_open [IsLocallyNoetherian X] (I : X.IdealSheafData) (U : X.Opens) (f : Y ⟶ X)
    [Flat f] : (close I U).comap f = close (I.comap f) (f ⁻¹ᵁ U) := by
  simpa only [close, ← comap_comp, morphismRestrict_ι] using
    (I.comap U.ι).comap_map_of_isPullback_of_flat f (isPullback_morphismRestrict f U).flip

end
end EPI.Incidence.Coble.Saturation
