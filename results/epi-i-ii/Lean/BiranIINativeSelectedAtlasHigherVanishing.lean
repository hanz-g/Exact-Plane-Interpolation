import BiranIINativeSelectedAtlasPushforward
import BiranIINativeSelectedVerticalProper
import BiranIINativeSelectedVerticalPrincipalAcyclicBasis
import BiranIINativeLocalAcyclicPushforwardVanishing

/-! Higher-cohomology vanishing for the actual selected native atlas,
using its same marked chart witnesses (not an independent model).
Properness of the actual projection gives local Noetherianity of its
source over the specified locally Noetherian base. The proved
principal basis and native pushforward vanishing comparison apply. -/
namespace BiranII.NativeSelectedAtlasHigherVanishing
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace reesAlgebra
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenDualFrame BiranII.NativeSelectedThreeFactorFrames
open BiranII.NativeSelectedHorizontalMarkedTransport
open BiranII.NativeSelectedVerticalProper
open BiranII.NativeSelectedVerticalPrincipalAcyclicBasis
open BiranII.NativeLocalAcyclicPushforwardVanishing
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w z

theorem actual_native_selected_atlas_higher_zero_iff
    {X Y Y₀ S P : Scheme.{u}} [IsIntegral X] [IsIntegral Y] [IsLocallyNoetherian Y]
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
    ∀ q : ℕ, Subsingleton (Cohomology ((Scheme.Modules.pullback b).obj L) (q+2)) ↔
      Subsingleton (Cohomology ((Scheme.Modules.pushforward p).obj ((Scheme.Modules.pullback b).obj L)) (q+2)) := by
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
  let _ : IsProper p := actual_native_selected_vertical_proper p W off hOff A J x hxJ j l hChart hCov
  let _ : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  let M := (Scheme.Modules.pullback b).obj L
  have hM := actual_native_selected_three_factor_frames b d w D₀ H L T M hD hH hT eL (Iso.refl _)
  obtain ⟨E,_hAff,_hPt,_hCov,hBasis,hAcyc⟩ :=
    actual_selected_vertical_native_principal_acyclic_basis p b d w r hOver D₀ H L T e₀ eL
      M (Iso.refl _) hM I hW W off hOff A J x hx hxJ hJ
      j l hChart hCov hI n (fun i => Classical.choice (eH i)) Q hQ eT
  let V : (Σ y : Y, Γ(Y,E y)) → Y.Opens := fun a => Y.basicOpen a.2
  intro q
  exact (actual_native_pushforward_higher_zero_iff_of_basis p V hBasis M hAcyc (q+1)).symm

end
end BiranII.NativeSelectedAtlasHigherVanishing
