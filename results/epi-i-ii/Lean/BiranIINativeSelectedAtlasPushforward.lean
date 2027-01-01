import BiranIINativeSelectedHorizontalMarkedTransport
import BiranIINativeSelectedVerticalPushforwardExact
import BiranIINativeSelectedThreeFactorFrames

/-! Thin application of the already verified native pushforward theorem to
the actual marked-chart predicate exported by the original horizontal atlas.
All maps, Rees charts, ideal restrictions and line factors are retained;
this is only the choice and frame argument isolated from the large physical
telescope. -/
namespace BiranII.NativeSelectedAtlasPushforward
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace reesAlgebra
open AlgebraicGeometry.Scheme.Modules EPI.ActualOpenDualFrame
open BiranII.NativeSelectedThreeFactorFrames BiranII.NativeSelectedVerticalPushforwardExact
open BiranII.NativeSelectedHorizontalMarkedTransport
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w z

theorem actual_native_selected_atlas_pushforward
    {X Y Y₀ S P : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (p : X ⟶ Y) (b : X ⟶ Y₀) (d : Y₀ ⟶ S) (w : Y₀ ⟶ P) (r : Y ⟶ P)
    (hOver : b ≫ w = p ≫ r)
    (D₀ : S.Modules) (H L : Y₀.Modules) (T : P.Modules)
    (e₀ : D₀ ≅ SheafOfModules.unit S.ringCatSheaf)
    (hD : HasNativeCofinalFrames D₀) (hH : HasNativeCofinalFrames H)
    (hT : HasNativeCofinalFrames T)
    (eL : L ≅ TauCeti.SheafOfModules.tensorProduct Y₀.sheaf ((Scheme.Modules.pullback d).obj D₀)
      (TauCeti.SheafOfModules.tensorProduct Y₀.sheaf H ((Scheme.Modules.pullback w).obj T)))
    (I : Y.IdealSheafData) (hW : (I.support.compl : Set ↥Y).Nonempty)
    (W : Y.Opens) (off : W.toScheme ⟶ X) (hOff : IsPullback (𝟙 W.toScheme) off W.ι p)
    {ι : Type w} (A : ι → CommRingCat.{u}) (J : ∀ i, Ideal (A i))
    (U : ι → Y.Opens) (n : ι → ℕ) (hCover : W ⊔ (⨆ i, U i) = ⊤)
    (hEach : ∀ i, NativeSelectedHorizontalMarkedChart p (A i) (J i) (U i) I
      ((Scheme.Modules.pullback b).obj H) (n i))
    {ν : Type z} (Q : ν → P.Opens) (hQ : (⨆ i, Q i) = ⊤)
    (eT : ∀ i, SheafOfModules.unit (Q i).toScheme.ringCatSheaf ≅ T.restrict (Q i).ι) :
    HasNativeCofinalFrames ((Scheme.Modules.pullback b).obj L) ∧
      ∀ (row : ShortComplex X.Modules), row.ShortExact →
        Nonempty (row.X₁ ≅ (Scheme.Modules.pullback b).obj L) →
        (row.map (Scheme.Modules.pushforward p)).ShortExact := by
  classical
  unfold NativeSelectedHorizontalMarkedChart at hEach
  choose j l x hj hr hl hChart hI hx hxJ hJ eH using hEach
  let _ : ∀ i, IsOpenImmersion (j i) := hj
  let _ : ∀ i, IsOpenImmersion (l i) := hl
  have hCov : W ⊔ (⨆ i, (j i).opensRange) = ⊤ := by
    have he (i : ι) : (j i).opensRange = U i :=
      TopologicalSpace.Opens.ext ((Scheme.Hom.coe_opensRange (j i)).trans (hr i))
    simp_rw [he]
    exact hCover
  refine ⟨actual_native_selected_three_factor_frames b d w D₀ H L T
    ((Scheme.Modules.pullback b).obj L) hD hH hT eL (Iso.refl _),?_⟩
  intro row hRow eRow
  obtain ⟨eM⟩ := eRow
  have hM := actual_native_selected_three_factor_frames b d w D₀ H L T row.X₁
    hD hH hT eL eM
  exact actual_selected_vertical_native_pushforward_exact p b d w r hOver
    D₀ H L T e₀ eL row hRow eM hM I hW W off hOff A J x hx hxJ hJ
    j l hChart hCov hI n (fun i => Classical.choice (eH i)) Q hQ eT

end
end BiranII.NativeSelectedAtlasPushforward
