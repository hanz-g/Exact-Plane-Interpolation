import BiranIINativeSelectedMarkedLocalizedChartData

namespace BiranII.NativeSelectedMarkedLocalizedChartData.Literal
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits reesAlgebra
open AlgebraicGeometry.Scheme.Modules
open BiranII.NativeFlatReesCanonicalProjection BiranII.NativeSelectedReesPrincipalChart
open BiranII.SelectedMarkedPrincipalFrame BiranII.NativeSelectedFrameImage
open BiranII.SelectedNonzeroAffineCenter BiranII.NativeReesPrincipalIntegrality
open BiranII.NativeSelectedMarkedPrincipalLine BiranII.NativeMarkedReesChartPrincipalLift
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w z

open BiranII.NativeTwoArmLineData BiranII.NativeTwoArmLineIso
open BiranII.NativeMarkedReesTwistTwoArm

theorem literal_actual_selected_marked_principal_localized_chart_data
    {X Y Y₀ S P : Scheme.{u}} [IsIntegral Y]
    (p : X ⟶ Y) (b : X ⟶ Y₀) (d : Y₀ ⟶ S) (w : Y₀ ⟶ P) (r : Y ⟶ P)
    (hOver : b ≫ w = p ≫ r)
    (D₀ : S.Modules) (H L : Y₀.Modules) (T : P.Modules)
    (e₀ : D₀ ≅ SheafOfModules.unit S.ringCatSheaf)
    (eL : L ≅ TauCeti.SheafOfModules.tensorProduct Y₀.sheaf ((Scheme.Modules.pullback d).obj D₀)
      (TauCeti.SheafOfModules.tensorProduct Y₀.sheaf H ((Scheme.Modules.pullback w).obj T)))
    (C : ShortComplex X.Modules) (eM : C.X₁ ≅ (Scheme.Modules.pullback b).obj L)
    (I : Y.IdealSheafData) (hW : (I.support.compl : Set ↥Y).Nonempty)
    {A : Type u} [CommRing A] (J : Ideal A) {a c : A} (ha : a ∈ J) (hc : c ∈ J)
    (hJ : Ideal.span ({a,c} : Set A) = J)
    {ι : Type w} (x : ι → A) (hx : ∀ i, x i ∈ J) (hxJ : Ideal.span (Set.range x) = J)
    (u : Spec (CommRingCat.of A) ⟶ Y) [IsOpenImmersion u]
    (l : Proj (grade J) ⟶ X) [IsOpenImmersion l]
    (hChart : IsPullback (Proj.toSpecCoeff (grade J)) l u p)
    (hI : I.comap u = Scheme.IdealSheafData.ofIdealTop
      (J.map (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom))
    (n : ℕ) (eH : (Scheme.Modules.pullback l).obj ((Scheme.Modules.pullback b).obj H) ≅ Proj.twistingSheaf (grade J) (n : ℤ))
    {ν : Type z} (Q : ν → P.Opens) (hQ : (⨆ i, Q i) = ⊤)
    (eT : ∀ i, SheafOfModules.unit (Q i).toScheme.ringCatSheaf ≅ T.restrict (Q i).ι)
    (y : Spec (CommRingCat.of A)) :
    ∃ g : A,
      let B := Localization.Away g
      let JB := J.map (algebraMap A B)
      let f : Proj (grade JB) ⟶ Proj (grade J) :=
        Proj.map (nativeFlatReesScalarGradedMap (S := B) J)
          (nativeFlatReesScalarGradedIrrelevant (S := B) J)
      let j := f ≫ l
      let E := u ''ᵁ PrimeSpectrum.basicOpen g
      ∃ hOpen : IsOpenImmersion j,
        let _ : IsOpenImmersion j := hOpen
        IsAffineOpen E ∧ u y ∈ E ∧ j.opensRange = p ⁻¹ᵁ E ∧
          IsIntegral (Proj (grade JB)) ∧
          algebraMap A B a ∈ JB ∧ algebraMap A B c ∈ JB ∧
          Ideal.span ({algebraMap A B a, algebraMap A B c} : Set B) = JB ∧
          Nonempty (C.X₁.restrict j ≅ Proj.twistingSheaf (grade JB) (n : ℤ)) := by
  exact BiranII.NativeSelectedMarkedLocalizedChartData.actual_selected_marked_principal_localized_chart_data p b d w r hOver D₀ H L T e₀ eL C eM
    I hW J ha hc hJ x hx hxJ u l hChart hI n eH Q hQ eT y

end
end BiranII.NativeSelectedMarkedLocalizedChartData.Literal
