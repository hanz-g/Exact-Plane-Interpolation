import BiranIINativeSelectedMarkedLocalLift

/-! Split the genuine localized Rees chart supplier from the generic later frame/quotient assembly. This preserves the original g, E, chart j, pivot generators and actual line iso. -/
namespace BiranII.NativeSelectedMarkedLocalizedChartData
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

/-- Exact original principal scalar, localized Rees chart and chosen
line iso, before constructing the two-arm frame record. -/
def NativeSelectedLocalizedChartData
    {X Y : Scheme.{u}} (p : X ⟶ Y) (C : ShortComplex X.Modules)
    {A : Type u} [CommRing A] (J : Ideal A) (a c : A)
    (u : Spec (CommRingCat.of A) ⟶ Y) [IsOpenImmersion u]
    (l : Proj (grade J) ⟶ X) [IsOpenImmersion l]
    (y : Spec (CommRingCat.of A)) (n : ℕ) : Prop :=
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
          Nonempty (C.X₁.restrict j ≅ Proj.twistingSheaf (grade JB) (n : ℤ))

theorem actual_selected_marked_principal_localized_chart_data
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
    NativeSelectedLocalizedChartData p C J a c u l y n := by
  obtain ⟨hDom,a₀,ha₀,ha₀'⟩ := actual_selected_nonzero_affine_center I hW J u y hI
  let _ : IsDomain A := hDom
  obtain ⟨i,g,hyg,hg,hgQ⟩ := actual_choose_marked_principal_frame u r Q hQ y
  let B := Localization.Away g
  let JB := J.map (algebraMap A B)
  let f : Proj (grade JB) ⟶ Proj (grade J) :=
    Proj.map (nativeFlatReesScalarGradedMap (S := B) J)
      (nativeFlatReesScalarGradedIrrelevant (S := B) J)
  let q : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of A) :=
    Spec.map (CommRingCat.ofHom (algebraMap A B))
  let j := f ≫ l
  let E := u ''ᵁ PrimeSpectrum.basicOpen g
  obtain ⟨hE,hj,hjOpen,hjRange⟩ := actual_native_selected_rees_principal_chart p J u l hChart g
  let _ : IsOpenImmersion j := hjOpen
  have hR : j.opensRange = p ⁻¹ᵁ E := by
    apply TopologicalSpace.Opens.ext
    exact (Scheme.Hom.coe_opensRange j).trans hjRange
  let _ : IsOpenImmersion q := by
    change IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away g))))
    infer_instance
  let D : (Spec (CommRingCat.of A)).Opens := PrimeSpectrum.basicOpen g
  have hqO : q.opensRange = D :=
    Scheme.Hom.opensRange_localizationAway (R := CommRingCat.of A) g
  have hq : Set.range q ⊆ (D : Set ↥(Spec (CommRingCat.of A))) :=
    ((Scheme.Hom.coe_opensRange q).symm.trans
      (congrArg (fun O : (Spec (CommRingCat.of A)).Opens => (O : Set ↥(Spec (CommRingCat.of A)))) hqO)).le
  have hIm : Set.range ((j ≫ b) ≫ w) ⊆ Set.range (Q i).ι :=
    actual_selected_principal_frame_image (Proj.toSpecCoeff (grade JB)) q u j p hj
      b w r hOver D (Q i) hq hgQ
  obtain ⟨e⟩ := actual_native_selected_marked_principal_line b d w D₀ H L T e₀ eL C.X₁ eM
    J g x hx hxJ l n eH (Q i) (eT i) hIm
  let e' : C.X₁.restrict j ≅ Proj.twistingSheaf (grade JB) (n : ℤ) :=
    (restrictFunctorIsoPullback j).app C.X₁ ≪≫ e
  have hInt : IsIntegral (Proj (grade JB)) := actual_native_rees_principal_integral J g hg a₀ ha₀ ha₀'
  have hA : algebraMap A B a ∈ JB := Ideal.mem_map_of_mem _ ha
  have hB : algebraMap A B c ∈ JB := Ideal.mem_map_of_mem _ hc
  have hAB := actual_native_rees_principal_pivots J g a c hJ
  have hyE : u y ∈ E := (u.apply_mem_image_iff).2 hyg
  exact ⟨g,hjOpen,hE,hyE,hR,hInt,hA,hB,hAB,⟨e'⟩⟩

end
end BiranII.NativeSelectedMarkedLocalizedChartData
