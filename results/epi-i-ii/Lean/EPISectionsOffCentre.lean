import EPI.SeamBlowCenterCover
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections

/-! Pullback on sections over the locus of an isomorphism. -/
namespace EPI.Incidence.Coble.Hartogs
open AlgebraicGeometry CategoryTheory Opposite AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
noncomputable section
set_option autoImplicit false
universe u
variable {X Y Z : Scheme.{u}} {f : X ⟶ Y} {U : Y.Opens}

theorem over_open (M : Y.Modules) (i : Z ⟶ X) [IsOpenImmersion i]
    [IsOpenImmersion (i ≫ f)] (u : f ⁻¹ᵁ U ≤ i.opensRange) (v : U ≤ (i ≫ f).opensRange) :
    Function.Bijective (f.pullbackSections M U) := by
  have hi := (i.bijective_pullbackSections_of_le_opensRange ((pullback f).obj M)
    (f ⁻¹ᵁ U) u).injective
  have h := (i ≫ f).bijective_pullbackSections_of_le_opensRange M U v
  have e := ConcreteCategory.bijective_of_isIso
    (((pullbackComp i f).inv.app M).app ((i ≫ f) ⁻¹ᵁ U))
  constructor
  · intro s t k
    apply h.injective
    apply e.injective
    rw [Scheme.Hom.pullbackSections_comp,Scheme.Hom.pullbackSections_comp,k]
  · intro t
    obtain ⟨a,ha⟩ := e.surjective (i.pullbackSections _ _ t)
    obtain ⟨s,rfl⟩ := h.surjective a
    rw [Scheme.Hom.pullbackSections_comp] at ha
    exact ⟨s,hi ha⟩

open ProjectiveMarks BlowCenter
open EPI.Incidence.Marked hiding X

variable {R : Type u} [CommRing R] (W : Ten → Fin 2 → R)

theorem off_centre (M : (Plane R).Modules) :
    Function.Bijective ((down W).pullbackSections M (outside W)) := by
  have ho : IsOpenImmersion (plain W ≫ down W) := by rw [plain_down]; infer_instance
  apply over_open M (plain W)
  · rw [plain_range]
  · intro x hx
    refine ⟨⟨x,hx⟩,?_⟩
    rw [plain_down]
    rfl

end
end EPI.Incidence.Coble.Hartogs
