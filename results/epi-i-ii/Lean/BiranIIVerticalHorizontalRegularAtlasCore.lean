import BiranIISecondReesPhysicalCutCoverCore
import BiranIIRegularPrincipalIdealOpenCover
import BiranIIWeightedHorizontalComplement

/-! The target vertical chart's actual open cover and the actual
horizontal ideal on its original complement. These fixed diagrams
do not re-elaborate the dependent native blowup telescope. -/
namespace BiranII.VerticalHorizontalRegularAtlasCore
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.SecondReesPhysicalCutCoverCore BiranII.RegularPrincipalIdealOpenCover
open BiranII.WeightedHorizontalComplement EPI.ActualNativeRegularIdealPullback
open scoped BigOperators AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w

theorem actual_horizontal_weighted_ideal_unit_on_vertical_off
    {X G B V : Scheme.{u}} {ν : Type w}
    (pG : G ⟶ X) (jB : B ⟶ G) (bV : B ⟶ V) (eV : V ⟶ X)
    (Q : ν → X.IdealSheafData) (s : Finset ν) (weight : ν → ℕ)
    (hb : jB ≫ pG = bV ≫ eV)
    (off : (eV ⁻¹ᵁ (⨅ a, Q a).support.compl).toScheme ⟶ B)
    (hOff : off ≫ bV = (eV ⁻¹ᵁ (⨅ a, Q a).support.compl).ι) :
    (((∏ a ∈ s, (((Q a).comap pG) ^ weight a)).comap jB).comap off) = ⊤ := by
  let J : X.IdealSheafData := ∏ a ∈ s, (Q a) ^ weight a
  let W : X.Opens := (⨅ a, Q a).support.compl
  let Wv : V.Opens := eV ⁻¹ᵁ W
  have hEq : J.comap pG = ∏ a ∈ s, ((Q a).comap pG) ^ weight a := by
    change (∏ a ∈ s, (Q a) ^ weight a).comap pG = _
    rw [Scheme.IdealSheafData.comap_prod]
    simp only [Scheme.IdealSheafData.comap_pow]
  have hArrow : off ≫ (jB ≫ pG) = Wv.ι ≫ eV :=
    (congrArg (off ≫ ·) hb).trans
      ((Category.assoc off bV eV).symm.trans (congrArg (· ≫ eV) hOff))
  have hPre : (Wv.ι ≫ eV) ⁻¹ᵁ W = ⊤ :=
    le_antisymm le_top (fun x _ => x.property)
  have hTop : J.comap (Wv.ι ≫ eV) = ⊤ :=
    original_weighted_ideals_on_center_complement Q s weight (Wv.ι ≫ eV) hPre
  calc
    _ = J.comap (off ≫ (jB ≫ pG)) := by
      rw [← hEq, Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp]
    _ = J.comap (Wv.ι ≫ eV) :=
      congrArg (fun g : Wv.toScheme ⟶ X => J.comap g) hArrow
    _ = ⊤ := hTop

theorem regular_horizontal_ideal_of_vertical_cut_chart_atlas
    {F Z : Scheme.{u}} {ν : Type w} (b : Z ⟶ F) (U : ν → F.Opens) (W : F.Opens)
    (hCover : W ⊔ (⨆ a, U a) = ⊤)
    {P : ν → Scheme.{u}} (proj : ∀ a, P a ⟶ (U a).toScheme)
    (ℓ : ∀ a, P a ⟶ Z) (off : W.toScheme ⟶ Z)
    (H : ∀ a, IsPullback (proj a) (ℓ a) (U a).ι b)
    (Hoff : IsPullback (𝟙 W.toScheme) off W.ι b) (J : Z.IdealSheafData)
    (hOff : J.comap off = ⊤)
    (hMarked : ∀ a, RegularPrincipalAroundEveryPoint (J.comap (ℓ a))) :
    RegularPrincipalAroundEveryPoint J := by
  have hO : IsOpenImmersion off :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) Hoff (inferInstance : IsOpenImmersion W.ι)
  have hM (a : ν) : IsOpenImmersion (ℓ a) :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) (H a)
      (inferInstance : IsOpenImmersion (U a).ι)
  let Cov := actual_rees_physical_cut_open_cover b U W hCover
    (fun a => (U a).ι) proj ℓ off (fun a => (U a).range_ι) H Hoff hM hO
  have hAtlas : ∀ a, RegularPrincipalAroundEveryPoint (J.comap (Cov.f a)) := by
    intro a
    change Option ν at a
    cases a with
    | none =>
        change RegularPrincipalAroundEveryPoint (J.comap off)
        rw [hOff]
        exact top_ideal_has_regular_principal_atlas W.toScheme
    | some a =>
        exact hMarked a
  exact regular_principal_ideal_of_actual_open_cover Cov J hAtlas

end
end BiranII.VerticalHorizontalRegularAtlasCore
