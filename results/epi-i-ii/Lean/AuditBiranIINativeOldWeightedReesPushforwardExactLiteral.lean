import BiranIINativeOldWeightedReesPushforwardExact
namespace BiranII.NativeOldWeightedReesPushforwardExact.Literal
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace reesAlgebra
open AlgebraicGeometry.Scheme.Modules EPI.ActualOpenDualFrame EPI.ActualSiteTensorSection
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w
theorem literal_actual_native_old_weighted_rees_pushforward_exact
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
    (C.map (Scheme.Modules.pushforward p)).ShortExact :=
  BiranII.NativeOldWeightedReesPushforwardExact.actual_native_old_weighted_rees_pushforward_exact
    p D₀ hD₀ H C hC eC hM I hW W off hOff A J x hx hxJ hJ u l hChart hCover hI n eH
end
end BiranII.NativeOldWeightedReesPushforwardExact.Literal
