import EPIPaperIRulingInfinity
import EPIPaperIRealizedOnBlowup

/-! Identify schematic zero ideals on an affine chart by testing all scalar algebras, including nonreduced ones. -/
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

theorem le_kernel (I : X.IdealSheafData) (f : Y ⟶ X) :
    I.comap f = ⊥ ↔ I ≤ f.ker := by
  rw [← le_bot_iff,← map_bot f, map_gc]

theorem spec_le (I J : (SpecOf R).IdealSheafData)
    (h : ∀ {S : Type u} [CommRing S] (φ : R →+* S),
      J.comap (ofRing φ) = ⊥ → I.comap (ofRing φ) = ⊥) : I ≤ J := by
  have : IsAffine J.subscheme := isAffine_of_isAffineHom J.subschemeι
  let f := J.subscheme.isoSpec.inv ≫ J.subschemeι
  have v : f.ker = J := by rw [Scheme.Hom.ker_comp_of_isIso,ker_subschemeι]
  have u := h (Spec.preimage f).hom
  change J.comap (Spec.map (Spec.preimage f)) = ⊥ → I.comap (Spec.map (Spec.preimage f)) = ⊥ at u
  rw [Spec.map_preimage,le_kernel,le_kernel,v] at u
  exact u le_rfl

theorem spec_eq (I J : (SpecOf R).IdealSheafData)
    (h : ∀ {S : Type u} [CommRing S] (φ : R →+* S),
      I.comap (ofRing φ) = ⊥ ↔ J.comap (ofRing φ) = ⊥) : I = J :=
  le_antisymm (spec_le _ _ (fun φ => (h φ).mpr)) (spec_le _ _ (fun φ => (h φ).mp))

theorem zero_test (L : InvertibleSheaf X) (s : Γ(L.obj,⊤)) (f : Y ⟶ X) :
    (L.zeroIdealSheaf s).comap f = ⊥ ↔ f.pullbackSections L.obj ⊤ s = 0 := by
  rw [← L.zeroIdealSheaf_pullbackSections]
  exact InvertibleSheaf.zeroIdealSheaf_eq_bot_iff _ _

end
end EPI.Incidence.Coble.SectionCurve
