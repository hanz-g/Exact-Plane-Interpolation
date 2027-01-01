import BiranIINativeSelectedVerticalPushforwardExact
import EPIActualSiteTensorPureSection

/-! The already proved selected Rees local quotient-lift theorem applies
to any actual base line with cofinal frames. We use a literal unit as
the unused first factor, symmetry, and the native unit pullback. In
particular no global trivialization of the actual old D₀ is required. -/
namespace BiranII.NativeOldWeightedReesPushforwardExact
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace reesAlgebra
open AlgebraicGeometry.Scheme.Modules EPI.ActualOpenDualFrame EPI.ActualSiteTensorSection
open BiranII.NativeSelectedVerticalPushforwardExact
open EPIPaperI.CriticalNativeUnitPullbackStructural
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w

theorem actual_native_old_weighted_rees_pushforward_exact
    {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (p : X ⟶ Y) (D₀ : Y.Modules) (hD₀ : HasNativeCofinalFrames D₀)
    (H : X.IdealSheafData) (C : ShortComplex X.Modules) (hC : C.ShortExact)
    (eC : C.X₁ ≅ siteTensor ((Scheme.Modules.pullback p).obj D₀) H.sheaf)
    (hM : HasNativeCofinalFrames C.X₁)
    (I : Y.IdealSheafData) (hW : (I.support.compl : Set ↥Y).Nonempty)
    (W : Y.Opens) (off : W.toScheme ⟶ X) (hOff : IsPullback (𝟙 W.toScheme) off W.ι p)
    {ι : Type w} (A : ι → CommRingCat.{u}) (J : ∀ i, Ideal (A i))
    (x : ∀ i, Fin 2 → A i) (hx : ∀ i j, x i j ∈ J i)
    (hxJ : ∀ i, Ideal.span (Set.range (x i)) = J i)
    (hJ : ∀ i, Ideal.span ({x i 0,x i 1} : Set (A i)) = J i)
    (u : ∀ i, Spec (A i) ⟶ Y) [∀ i, IsOpenImmersion (u i)]
    (l : ∀ i, Proj (grade (J i)) ⟶ X) [∀ i, IsOpenImmersion (l i)]
    (hChart : ∀ i, IsPullback (Proj.toSpecCoeff (grade (J i))) (l i) (u i) p)
    (hCover : W ⊔ (⨆ i, (u i).opensRange) = ⊤)
    (hI : ∀ i, I.comap (u i) = Scheme.IdealSheafData.ofIdealTop
      ((J i).map (Scheme.ΓSpecIso (A i)).inv.hom))
    (n : ι → ℕ)
    (eH : ∀ i, (Scheme.Modules.pullback (l i)).obj H.sheaf ≅
      Proj.twistingSheaf (grade (J i)) (n i : ℤ)) :
    (C.map (Scheme.Modules.pushforward p)).ShortExact := by
  classical
  let O : Y.Modules := SheafOfModules.unit Y.ringCatSheaf
  let D := (Scheme.Modules.pullback p).obj D₀
  let K := H.sheaf
  let L := siteTensor D K
  let eL : L ≅ siteTensor ((Scheme.Modules.pullback p).obj O) (siteTensor K D) :=
    TauCeti.SheafOfModules.tensorProductComm X.sheaf D K ≪≫
      (TauCeti.SheafOfModules.tensorProductUnitIsoLeft X.sheaf (siteTensor K D)).symm ≪≫
      TauCeti.SheafOfModules.tensorProductCongrLeft X.sheaf
        (N := siteTensor K D) (nativePullbackUnitIso p).symm
  let eM : C.X₁ ≅ (Scheme.Modules.pullback (𝟙 X)).obj L :=
    eC ≪≫ ((Scheme.Modules.pullbackId X).app L).symm
  let F := {U : Y.Opens // Nonempty
    (SheafOfModules.unit U.toScheme.ringCatSheaf ≅ D₀.restrict U.ι)}
  let Q : F → Y.Opens := fun a => a.val
  have hQ : (⨆ i, Q i) = ⊤ := by
    apply top_unique
    intro y _hy
    obtain ⟨U,_hU,hy,he⟩ := hD₀ ⊤ y (Opens.mem_top y)
    exact Opens.mem_iSup.mpr ⟨⟨U,he⟩,hy⟩
  let eT (a : F) : SheafOfModules.unit (Q a).toScheme.ringCatSheaf ≅ D₀.restrict (Q a).ι :=
    Classical.choice a.property
  let eH' (i : ι) : (Scheme.Modules.pullback (l i)).obj ((Scheme.Modules.pullback (𝟙 X)).obj K) ≅
      Proj.twistingSheaf (grade (J i)) (n i : ℤ) :=
    (Scheme.Modules.pullback (l i)).mapIso ((Scheme.Modules.pullbackId X).app K) ≪≫ eH i
  exact actual_selected_vertical_native_pushforward_exact p (𝟙 X) p p (𝟙 Y)
    (by simp) O K L D₀ (Iso.refl O) eL C hC eM hM I hW W off hOff
    A J x hx hxJ hJ u l hChart hCover hI n eH' Q hQ eT

end
end BiranII.NativeOldWeightedReesPushforwardExact
