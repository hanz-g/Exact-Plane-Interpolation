import EPIPaperISectionCurveTest

/-! A frame test recovers the full local ideal and is stable under arbitrary scalar change. -/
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

theorem principal_test (r : R) (φ : R →+* S) :
    (principal r).comap (ofRing φ) = ⊥ ↔ φ r = 0 := by
  rw [principal,ofRing,BlowCenter.pull_spec,Ideal.map_span,Set.image_singleton]
  exact RulingPoint.principal_bot _

theorem chart_test (L : InvertibleSheaf X) (s : Γ(L.obj,⊤)) (a : SpecOf R ⟶ X) (r : R)
    (h : ∀ {S : Type u} [CommRing S] (φ : R →+* S),
      (ofRing φ ≫ a).pullbackSections L.obj ⊤ s = 0 ↔ φ r = 0) :
    (L.zeroIdealSheaf s).comap a = principal r := by
  apply spec_eq
  intro S _ φ
  rw [← comap_comp,zero_test,principal_test]
  exact h φ

theorem frame_test {M : X.Modules} (s : Γ(M,⊤)) {U : X.Opens}
    (e : SheafOfModules.unit U.toScheme.ringCatSheaf ≅ M.restrict U.ι)
    (b : Γ(M,U)) (h : ∀ s : Γ(M,U), ∃ c : Γ(X,U), c • b = s)
    (r : Γ(X,U)) (v : M.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op s = r • b)
    (a : Y ⟶ X) (k : ⊤ ≤ a ⁻¹ᵁ U) :
    a.pullbackSections M ⊤ s = 0 ↔ a.appLE U ⊤ k r = 0 := by
  have u := a.pullbackSectionsLE_map M ⊤ ⊤ a.preimage_top.ge (homOfLE (le_top : U ≤ ⊤)) k s
  rw [Scheme.Hom.pullbackSectionsLE_top,v] at u
  rw [← u]
  exact Hartogs.pull_frame_zero a e b h ⊤ k r

end
end EPI.Incidence.Coble.SectionCurve
