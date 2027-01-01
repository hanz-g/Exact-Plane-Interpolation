import EPIPaperIBridgeComparisonCommonSection

/-! The parameter vanishes in the old quotient and its determinant can be read before restricting a line -/
namespace EPI.Incidence.Coble.TwoWeights.BridgeComparison
noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
universe u
variable {X Y Z S C B : Scheme.{u}} {p : Y ⟶ X} {s : Z ⟶ Y} {b : Z ⟶ X}
    {v : B ⟶ X} {w : B ⟶ Y} {t : B ⟶ Z} {M N : X.Modules}
local notation "pb" => Scheme.Modules.pullback
variable {A : Y.Modules} (e : b = s ≫ p) (F : (pb p).obj M ⟶ A)
open MonoidalCategory
variable (J : X.IdealSheafData)
variable (r : 𝟙_ X.Modules ⟶ M)
variable (k : S ⟶ X) [IsClosedImmersion k] (i : C ⟶ S)
    (h : k.ker ≤ J) (a : 𝟙_ X.Modules ≅ k.ker.sheaf)
local notation "β₀" => (i ≫ k)
local notation "ξ" => (a.hom ≫ Scheme.IdealSheafData.sheafHomOfLE k.ker h)
local notation "u₀" => (rfl : i ≫ k = i ≫ k)

open CategoryTheory.Limits

theorem old_kills : (pb k).map (k.ker.sheafHomOfLE h) ≫ J.pullbackSheafHom k = 0 := by
  apply ((pullbackPushforwardAdjunction k).homEquiv _ _).injective
  rw [transpose_zero,Adjunction.homEquiv_naturality_left,
    Adjunction.homEquiv_unit]
  exact restrict_zero k J h

theorem old_value : take k ξ ≫ J.pullbackSheafHom k = 0 := by
  rw [take_comp,Category.assoc,old_kills,comp_zero]

omit [IsClosedImmersion k] in
theorem pulled_parameter :
    ∃ b : 𝟙_ C.Modules ≅ (pb β₀).obj k.ker.sheaf,
      take β₀ ξ = parameter k J i b h :=
  ⟨(pullbackObjUnitIso β₀).symm ≪≫ (pb β₀).mapIso a, take_comp _ _⟩

theorem old_cross {A B : C.Modules} (p : (pb β₀).obj J.sheaf ⟶ A)
    (q : (pb β₀).obj J.sheaf ⟶ B) :
    ∃ f : (pb i).obj (J.comap k).sheaf ⟶ A ⊗ B,
      leg u₀ (J.pullbackSheafHom k) ≫ f = cross (take β₀ ξ) p q := by
  obtain ⟨b,hb⟩ := pulled_parameter J k i h a
  obtain ⟨f,hf⟩ := elimination k J h i b p q
  refine ⟨f,?_⟩
  rw [leg,via_refl,Category.assoc,hf,hb,(pullbackComp i k).inv_hom_id_app_assoc]

end
end EPI.Incidence.Coble.TwoWeights.BridgeComparison
