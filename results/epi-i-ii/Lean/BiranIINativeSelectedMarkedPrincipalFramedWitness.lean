import BiranIINativeSelectedMarkedLocalizedChartData

/-! Original exact marked witness, assembled from the same actual localized chart eprime and the generic native two-arm data. No new principal scalar or geometric chart. -/
namespace BiranII.NativeSelectedMarkedPrincipalFramedWitness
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

open BiranII.NativeSelectedMarkedLocalizedChartData

/-- The actual localized marked chart, its full two-arm frame data and
the section-lift property, on one and the same base open. -/
def NativeMarkedPrincipalFramedChart
    {X Y Z : Scheme.{u}} (j : Z ⟶ X) [IsOpenImmersion j]
    (p : X ⟶ Y) (E : Y.Opens) (y : Y) (C : ShortComplex X.Modules) : Prop :=
  IsAffineOpen E ∧ y ∈ E ∧ j.opensRange = p ⁻¹ᵁ E ∧
    Nonempty (NativeTwoArmLineData (C.X₁.restrict j)) ∧
    ∀ s : Γ(Y,E), Function.Surjective (C.g.app (p ⁻¹ᵁ Y.basicOpen s))

/-- The exact original witness, expressed rigidly to avoid repeating
the large marked geometry at the generic arm construction. -/
def NativeSelectedMarkedFramedWitnessData
    {X Y : Scheme.{u}} (p : X ⟶ Y) (C : ShortComplex X.Modules)
    {A : Type u} [CommRing A] (J : Ideal A)
    (u : Spec (CommRingCat.of A) ⟶ Y) [IsOpenImmersion u]
    (l : Proj (grade J) ⟶ X) [IsOpenImmersion l]
    (y : Spec (CommRingCat.of A)) (_n : ℕ) : Prop :=
    ∃ g : A,
      let B := Localization.Away g
      let JB := J.map (algebraMap A B)
      let f : Proj (grade JB) ⟶ Proj (grade J) :=
        Proj.map (nativeFlatReesScalarGradedMap (S := B) J)
          (nativeFlatReesScalarGradedIrrelevant (S := B) J)
      let j := f ≫ l
      let E := u ''ᵁ PrimeSpectrum.basicOpen g
      ∃ hOpen : IsOpenImmersion j,
        @NativeMarkedPrincipalFramedChart X Y (Proj (grade JB)) j hOpen p E (u y) C

private theorem framedWitnessOfLocalizedData
    {X Y : Scheme.{u}} (p : X ⟶ Y) (C : ShortComplex X.Modules)
    {A : Type u} [CommRing A] (J : Ideal A) (a c : A)
    (u : Spec (CommRingCat.of A) ⟶ Y) [IsOpenImmersion u]
    (l : Proj (grade J) ⟶ X) [IsOpenImmersion l]
    (y : Spec (CommRingCat.of A)) (n : ℕ)
    (hC : C.ShortExact) (h : NativeSelectedLocalizedChartData p C J a c u l y n) :
    NativeSelectedMarkedFramedWitnessData p C J u l y n := by
  obtain ⟨g,hOpen,hE,hyE,hR,hInt,hA,hB,hAB,⟨e⟩⟩ := h
  let B := Localization.Away g
  let JB := J.map (algebraMap A B)
  let f : Proj (grade JB) ⟶ Proj (grade J) :=
    Proj.map (nativeFlatReesScalarGradedMap (S := B) J)
      (nativeFlatReesScalarGradedIrrelevant (S := B) J)
  let j := f ≫ l
  let E := u ''ᵁ PrimeSpectrum.basicOpen g
  let _ : IsOpenImmersion j := hOpen
  let _ : IsIntegral (Proj (grade JB)) := hInt
  let e' : C.X₁.restrict j ≅ Proj.twistingSheaf (grade JB) (n : ℤ) := e
  obtain ⟨arms⟩ := actual_native_marked_rees_twist_two_arm_data JB hA hB hAB n
  let frames : NativeTwoArmLineData (C.X₁.restrict j) :=
    ⟨arms.U,arms.V,arms.cov,arms.affU,arms.affV,arms.affW,
      native_frame_from_module_iso e' arms.U arms.eU,
      native_frame_from_module_iso e' arms.V arms.eV,
      native_signed_difference_of_module_iso e' arms.U arms.V arms.diff⟩
  refine ⟨g,hOpen,?_⟩
  change NativeMarkedPrincipalFramedChart j p E (u y) C
  refine ⟨hE,hyE,hR,⟨frames⟩,?_⟩
  intro s
  exact native_open_chart_principal_lift_of_data j p E hR C hC
    (Proj.twistingSheaf (grade JB) (n : ℤ)) e' arms s

theorem actual_selected_marked_principal_framed_witness
    {X Y Y₀ S P : Scheme.{u}} [IsIntegral Y]
    (p : X ⟶ Y) (b : X ⟶ Y₀) (d : Y₀ ⟶ S) (w : Y₀ ⟶ P) (r : Y ⟶ P)
    (hOver : b ≫ w = p ≫ r)
    (D₀ : S.Modules) (H L : Y₀.Modules) (T : P.Modules)
    (e₀ : D₀ ≅ SheafOfModules.unit S.ringCatSheaf)
    (eL : L ≅ TauCeti.SheafOfModules.tensorProduct Y₀.sheaf ((Scheme.Modules.pullback d).obj D₀)
      (TauCeti.SheafOfModules.tensorProduct Y₀.sheaf H ((Scheme.Modules.pullback w).obj T)))
    (C : ShortComplex X.Modules) (hC : C.ShortExact) (eM : C.X₁ ≅ (Scheme.Modules.pullback b).obj L)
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
    NativeSelectedMarkedFramedWitnessData p C J u l y n := by
  exact framedWitnessOfLocalizedData p C J a c u l y n hC
    (actual_selected_marked_principal_localized_chart_data p b d w r hOver
      D₀ H L T e₀ eL C eM I hW J ha hc hJ x hx hxJ u l hChart hI n eH Q hQ eT y)

end
end BiranII.NativeSelectedMarkedPrincipalFramedWitness
