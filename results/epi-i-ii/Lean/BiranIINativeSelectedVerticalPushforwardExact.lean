import BiranIINativeSelectedMarkedLocalLift
import BiranIINativeSelectedOffCenterLocalLift
import BiranIINativePushforwardPointwiseAffineLifts

/-! The actual marked native Rees charts and the actual off-center identity
cover the same selected vertical component. Given its original three
line factors and their marked-chart H comparisons, genuine direct image
preserves the supplied short exact row. No Cech group is called H¹. -/
namespace BiranII.NativeSelectedVerticalPushforwardExact
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace reesAlgebra
open AlgebraicGeometry.Scheme.Modules EPI.ActualOpenDualFrame
open BiranII.NativeSelectedMarkedLocalLift BiranII.NativeSelectedOffCenterLocalLift
open BiranII.NativePushforwardPointwiseAffineLifts
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w z

theorem actual_selected_vertical_native_pushforward_exact
    {X Y Y₀ S P : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (p : X ⟶ Y) (b : X ⟶ Y₀) (d : Y₀ ⟶ S) (w : Y₀ ⟶ P) (r : Y ⟶ P)
    (hOver : b ≫ w = p ≫ r)
    (D₀ : S.Modules) (H L : Y₀.Modules) (T : P.Modules)
    (e₀ : D₀ ≅ SheafOfModules.unit S.ringCatSheaf)
    (eL : L ≅ TauCeti.SheafOfModules.tensorProduct Y₀.sheaf ((Scheme.Modules.pullback d).obj D₀)
      (TauCeti.SheafOfModules.tensorProduct Y₀.sheaf H ((Scheme.Modules.pullback w).obj T)))
    (C : ShortComplex X.Modules) (hC : C.ShortExact) (eM : C.X₁ ≅ (Scheme.Modules.pullback b).obj L)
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
    (eH : ∀ i, (Scheme.Modules.pullback (l i)).obj ((Scheme.Modules.pullback b).obj H) ≅
      Proj.twistingSheaf (grade (J i)) (n i : ℤ))
    {ν : Type z} (Q : ν → P.Opens) (hQ : (⨆ i, Q i) = ⊤)
    (eT : ∀ i, SheafOfModules.unit (Q i).toScheme.ringCatSheaf ≅ T.restrict (Q i).ι) :
    (C.map (Scheme.Modules.pushforward p)).ShortExact := by
  apply actual_native_pushforward_of_pointwise_affine_lifts p C hC
  intro y
  have hy : y ∈ W ⊔ (⨆ i, (u i).opensRange) := hCover.symm ▸ Opens.mem_top y
  rcases Opens.mem_sup.mp hy with hy | hy
  · exact actual_selected_off_center_principal_lifts p W off hOff C hC hM y hy
  · obtain ⟨i,hi⟩ := Opens.mem_iSup.mp hy
    obtain ⟨a,rfl⟩ := Scheme.Hom.mem_opensRange.mp hi
    exact actual_selected_marked_principal_base_lifts p b d w r hOver D₀ H L T e₀ eL C hC eM
      I hW (J i) (hx i 0) (hx i 1) (hJ i) (x i) (hx i) (hxJ i) (u i) (l i) (hChart i)
      (hI i) (n i) (eH i) Q hQ eT a

end
end BiranII.NativeSelectedVerticalPushforwardExact
