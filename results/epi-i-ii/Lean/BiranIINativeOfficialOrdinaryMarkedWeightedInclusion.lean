import BiranIINativeOfficialOrdinaryMarkedWeightedSections
import BiranIINativeWeightedLineImageInclusion

/-! The actual official finite ordinary marked blowup, with ALL same labelled nonnegative ideal
weights and a native framed line. This is the direct value refinement of the official
weighted-image theorem: the actual upstairs ideal multiplication is the unit-pullback of the
downstairs product-ideal multiplication. All eH and eD are constructed by the existing actual
geometric providers, not premises. Keep the native base scheme polymorphic so the large concrete
original PC2 telescope does not have to be elaborated here. -/
namespace BiranII.NativeOfficialOrdinaryMarkedWeightedInclusion
open AlgebraicGeometry CategoryTheory Scheme.Modules
open BiranII.NativeOfficialOrdinaryMarkedWeightedSections
open BiranII.NativeWeightedLineImageInclusion BiranII.NativeIdealLineMultiplication
open BiranII.NativePushforwardGlobalSectionsCokernel BiranII.NativeIsoGroundGlobalSections
open EPI.ActualOpenDualFrame EPI.ActualSiteTensorSection
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u v
variable {k : Type u} [Field k] {Y : Scheme.{u}}
variable (π : Y ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 2 π] [IsSeparated π]
variable {ι : Type v} [Fintype ι] (m : ι → (Spec (CommRingCat.of k) ⟶ Y))
variable (hbase : ∀ i, m i ≫ π = 𝟙 (Spec (CommRingCat.of k)))
include π hbase

theorem actual_native_official_ordinary_marked_weighted_inclusion_all
    (distinct : Function.Injective (fun i => m i (⊥ : PrimeSpectrum k)))
    (Q : Y.Modules) (hQ : HasNativeCofinalFrames Q) :
    let I : Y.IdealSheafData := ⨅ i, (m i).ker
    let β := I.blowupToBase
    let _ : Y.Over (Spec (CommRingCat.of k)) := ⟨π⟩
    let _ : I.blowup.Over (Spec (CommRingCat.of k)) := ⟨β ≫ π⟩
    ∀ n : ι → ℕ,
      let K : Y.IdealSheafData := ∏ i, (m i).ker ^ n i
      let H := K.comap β
      let Qup := (pullback β).obj Q
      let L := siteTensor Qup H.sheaf
      ∃ (eD : (pushforward β).obj L ≅ siteTensor Q K.sheaf)
        (E : Γ(L,⊤) ≃ₗ[k] Γ(siteTensor Q K.sheaf,⊤)),
        (pushforward β).map (nativeIdealLineMultiplication H Qup) =
          eD.hom ≫ nativeIdealLineMultiplication K Q ≫
            (pullbackPushforwardAdjunction β).unit.app Q ∧
        (∀ x : Γ(L,⊤), E x = eD.hom.app ⊤ x) ∧
        ∀ x : Γ(L,⊤), (nativeIdealLineMultiplication H Qup).app ⊤ x =
          ((pullbackPushforwardAdjunction β).unit.app Q).app ⊤
            ((nativeIdealLineMultiplication K Q).app ⊤ (E x)) := by
  intro I β overY overX n K H Qup L
  let _ : Y.Over (Spec (CommRingCat.of k)) := overY
  let _ : I.blowup.Over (Spec (CommRingCat.of k)) := overX
  let _ : β.IsOver (Spec (CommRingCat.of k)) := ⟨rfl⟩
  obtain ⟨_,_,_,eH,hH⟩ := actual_native_official_ordinary_marked_weighted_image_all
    π m hbase distinct n
  obtain ⟨eD,hD⟩ := actual_native_weighted_line_image_with_inclusion
    β Q H K L hQ (Iso.refl _) eH hH
  have hD' : (pushforward β).map (nativeIdealLineMultiplication H Qup) =
      eD.hom ≫ nativeIdealLineMultiplication K Q ≫
        (pullbackPushforwardAdjunction β).unit.app Q := by
    simpa only [Iso.refl_hom,Category.id_comp] using hD
  let E := (nativeActualPushforwardGlobalSectionsEquiv k β L).symm.trans
    (nativeActualModuleIsoGroundSections k eD)
  refine ⟨eD,E,hD',fun _ => rfl,?_⟩
  intro x
  have hs := congrArg (fun f : (pushforward β).obj L ⟶ (pushforward β).obj Qup =>
    f.app ⊤ x) hD'
  exact hs

end
end BiranII.NativeOfficialOrdinaryMarkedWeightedInclusion
