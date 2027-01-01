import BiranIISecondReesPhysicalCutGluedIso

/-! Two actual models over the same base, with the same fixed marked
chart schemes and arrows into the base and the same off chart, are
canonically isomorphic. Reuse the old strict physical-cut gluer,
and use literally one ReesChartData for both comparisons. -/
namespace EPI.ActualSamePhysicalCutChartsIso
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalFirstCenterRelativeIndex BiranII.SecondRelativeReesFixedDiagram
open BiranII.SecondRelativeReesFixedGluing
open BiranII.SecondReesPhysicalCutChartData BiranII.SecondReesPhysicalCutMixedOverlapCore
open BiranII.SecondReesPhysicalCutCocone BiranII.SecondReesPhysicalCutGluedIso
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w

variable {F Z Z' : Scheme.{u}} {ν : Type w} [Finite ν] {A P : ν → Scheme.{u}}
variable (U : ν → F.Opens) (W : F.Opens) (b : Z ⟶ F) (b' : Z' ⟶ F)
variable (j : ∀ a, A a ⟶ F) (p : ∀ a, P a ⟶ A a)
variable (ℓ : ∀ a, P a ⟶ Z) (ℓ' : ∀ a, P a ⟶ Z')
variable (off : W.toScheme ⟶ Z) (off' : W.toScheme ⟶ Z')

/-- The actual chart comparison draws both isos from one shared
native diagram, retaining the marked and off arrows. -/
theorem actual_two_physical_cut_models_iso_of_same_corners
    (hOpen : ∀ a, IsOpenImmersion (j a))
    (hRange : ∀ a, Set.range (j a) = (U a : Set F))
    (H : ∀ a, IsPullback (p a) (ℓ a) (j a) b)
    (H' : ∀ a, IsPullback (p a) (ℓ' a) (j a) b')
    (Hoff : IsPullback (𝟙 W.toScheme) off W.ι b)
    (Hoff' : IsPullback (𝟙 W.toScheme) off' W.ι b')
    (hCover : W ⊔ (⨆ a, U a) = ⊤)
    (hSep : ∀ a c, a ≠ c → U a ⊓ U c ≤ W) :
    ∃ E : Z ≅ Z', E.hom ≫ b' = b ∧
      (∀ a, ℓ a ≫ E.hom = ℓ' a) ∧ off ≫ E.hom = off' := by
  let D := physicalCutReesCharts U W b j p ℓ off hOpen hRange H Hoff
  have hC (a : ν) :
      IsPullback (p a ≫ (D.affineIso a).hom) (ℓ' a) (U a).ι b' := by
    refine (H' a).of_iso (Iso.refl _) (D.affineIso a) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
    · exact (Category.id_comp _).symm
    · simp
    · exact (Category.comp_id _).trans (D.affineFac a).symm
    · simp
  have hMix (a : ν) (O : F.Opens) (hO : O ≤ W) (hU : O ≤ U a) :
      D.mixed a O hO hU ≫ ℓ' a = F.homOfLE hO ≫ off' := by
    obtain ⟨γ,hγ,hγInto⟩ :=
      physical_cut_mixed_overlap_transition b' W (U a) O hO hU
        off' (ℓ' a) (p a ≫ (D.affineIso a).hom) Hoff' (hC a)
    have hγp : γ ≫ (p a ≫ (D.affineIso a).hom) = F.homOfLE hU :=
      hγ.w.trans (Category.id_comp _)
    have he : γ = D.mixed a O hO hU :=
      D.chartData.offLift_unique a O hO hU γ hγp
    exact (congrArg (fun m => m ≫ ℓ' a) he).symm.trans hγInto
  let D' : PhysicalCutReesCharts U W b' j p ℓ' off' :=
    { affineIso := D.affineIso, affineFac := D.affineFac, cartesian := hC,
      offCartesian := Hoff', mixed := D.mixed, mixedCartesian := D.mixedCartesian,
      mixedIntoCut := hMix }
  let G := gluedPhysicalRees D.chartData hCover hSep
  let E₁ : G ≅ Z := physicalCutRelativeGluingIso D hCover hSep
  let E₂ : G ≅ Z' := physicalCutRelativeGluingIso D' hCover hSep
  let E : Z ≅ Z' := E₁.symm ≪≫ E₂
  have h₁ : E₁.hom ≫ b = gluedPhysicalReesProjection D.chartData hCover hSep :=
    physicalCutRelativeGluingIso_toBase D hCover hSep
  have h₂ : E₂.hom ≫ b' = gluedPhysicalReesProjection D.chartData hCover hSep :=
    physicalCutRelativeGluingIso_toBase D' hCover hSep
  refine ⟨E,?_ ,?_ ,?_⟩
  · change (E₁.inv ≫ E₂.hom) ≫ b' = b
    rw [Category.assoc, h₂, ← h₁, E₁.inv_hom_id_assoc]
  · intro a
    let t : FirstCenterTag U W := FirstCenterTag.marked a
    let c : P a ⟶ G := gluedPhysicalReesChart D.chartData hCover hSep t
    have hc₁ : c ≫ E₁.hom = ℓ a := physicalCutRelativeGluingIso_onChart D hCover hSep t
    have hc₂ : c ≫ E₂.hom = ℓ' a := physicalCutRelativeGluingIso_onChart D' hCover hSep t
    have hmid : (c ≫ E₁.hom) ≫ E.hom = c ≫ E₂.hom := by
      change (c ≫ E₁.hom) ≫ (E₁.inv ≫ E₂.hom) = c ≫ E₂.hom
      rw [Category.assoc, E₁.hom_inv_id_assoc]
    exact Eq.trans
      (congrArg (fun m : P a ⟶ Z => m ≫ E.hom) hc₁.symm)
      (Eq.trans hmid hc₂)
  · let t : FirstCenterTag U W := FirstCenterTag.off W le_rfl
    let c : W.toScheme ⟶ G := gluedPhysicalReesChart D.chartData hCover hSep t
    have h₃ : c ≫ E₁.hom = F.homOfLE (le_rfl : W ≤ W) ≫ off :=
      physicalCutRelativeGluingIso_onChart D hCover hSep t
    have h₄ : c ≫ E₂.hom = F.homOfLE (le_rfl : W ≤ W) ≫ off' :=
      physicalCutRelativeGluingIso_onChart D' hCover hSep t
    have hc₁ : c ≫ E₁.hom = off := h₃.trans (by rw [F.homOfLE_rfl,Category.id_comp])
    have hc₂ : c ≫ E₂.hom = off' := h₄.trans (by rw [F.homOfLE_rfl,Category.id_comp])
    have hmid : (c ≫ E₁.hom) ≫ E.hom = c ≫ E₂.hom := by
      change (c ≫ E₁.hom) ≫ (E₁.inv ≫ E₂.hom) = c ≫ E₂.hom
      rw [Category.assoc, E₁.hom_inv_id_assoc]
    exact Eq.trans
      (congrArg (fun m : W.toScheme ⟶ Z => m ≫ E.hom) hc₁.symm)
      (Eq.trans hmid hc₂)

end
end EPI.ActualSamePhysicalCutChartsIso
