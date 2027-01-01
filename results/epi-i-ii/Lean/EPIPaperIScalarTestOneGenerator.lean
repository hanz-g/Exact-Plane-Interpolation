import EPIPaperIScalarWeightedBounds

/-! A map from a locally trivial line to a direct image can be tested on one frame near the entire image. -/
namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf LineBundleClass)
open scoped AlgebraicGeometry
universe u
variable {X : Scheme.{u}} {V W T D : X.Modules} {U O : X.Opens} {m : ℕ}
variable {M L P : InvertibleSheaf X}

open TopologicalSpace
variable {Y : Scheme.{u}} {F : Y.Modules} {I : X.IdealSheafData}


theorem push_restrict_injective (g : Y ⟶ X) (F : Y.Modules)
    (p : Set.range g ⊆ U) (O : X.Opens) :
    Function.Injective (((pushforward g).obj F).presheaf.map
      (homOfLE (show O ⊓ U ≤ O from inf_le_left)).op) := by
  let i := (Opens.map g.base).map (homOfLE (show O ⊓ U ≤ O from inf_le_left))
  have v : g ⁻¹ᵁ O ≤ g ⁻¹ᵁ (O ⊓ U) := fun x h => ⟨h,p ⟨x,rfl⟩⟩
  have : IsIso i := ⟨homOfLE v,Subsingleton.elim _ _,Subsingleton.elim _ _⟩
  exact (ConcreteCategory.bijective_of_isIso (F.presheaf.map i.op)).1

theorem push_frame_zero (g : Y ⟶ X) (p : Set.range g ⊆ U) (e : LineFrame T U)
    (f : T ⟶ (pushforward g).obj F) (a : f.app U e.section₀ = 0) : f = 0 := by
  apply Scheme.Modules.hom_ext
  intro O
  ext x
  apply push_restrict_injective g F p O
  let i := homOfLE (show O ⊓ U ≤ O from inf_le_left)
  let j := homOfLE (show O ⊓ U ≤ U from inf_le_right)
  obtain ⟨r,h⟩ := (e.frame _ j).2 (T.presheaf.map i.op x)
  rw [← Hom.naturality_apply,← h,Hom.app_smul,Hom.naturality_apply,a]
  let S := (pushforward g).obj F
  change r • (S.presheaf.map j.op).hom 0 = (S.presheaf.map i.op).hom 0
  rw [map_zero,smul_zero,map_zero]

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
