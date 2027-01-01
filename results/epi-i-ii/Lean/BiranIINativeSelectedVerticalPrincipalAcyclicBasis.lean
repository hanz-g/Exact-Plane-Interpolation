import BiranIINativeSelectedMarkedPrincipalFramedWitness
import BiranIINativeSelectedOffCenterPrincipalFramedWitness
import BiranIINativeTwoArmPrincipalFramedCover
import BiranIINativePrincipalBasisHOne
import BiranIINativeOpenImmersionSubopenCohomologyVanishing
import BiranIINativeNoetherianAffineTildeAcyclic
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.Topology.Sheaves.MayerVietoris
import TauCeti.CategoryTheory.Sites.SheafCohomology.MayerVietoris

/-! Actual same original marked and off-center chart basis, with H¹ already native from exact generic resolution lifts and higher cohomology from the actual framed affine two-arm opens. No extra acyclicity premise or independent model. -/
namespace BiranII.NativeSelectedVerticalPrincipalAcyclicBasis
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace reesAlgebra
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenDualFrame
open BiranII.NativeSelectedMarkedPrincipalFramedWitness
open BiranII.NativeSelectedOffCenterPrincipalFramedWitness
open BiranII.NativeFlatReesCanonicalProjection BiranII.NativeTwoArmLineData
open BiranII.NativeTwoArmPrincipalFramedCover BiranII.NativePrincipalBasisHOne
open BiranII.NativePushforwardTwoArmExact
open BiranII.NativeOpenImmersionCohomologyVanishing
open BiranII.NativeOpenImmersionSubopenCohomologyVanishing
open BiranII.NativeGenericPointLineResolution
open BiranII.NativeNoetherianAffineTildeAcyclic
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w z

/-- An actual framed affine open of a locally Noetherian scheme is
acyclic by the exact Noetherian Spec unit theorem, transported along
the CANONICAL affine chart and the specified genuine frame. -/
private theorem framedAffineOpenZero
    {X : Scheme.{u}} [IsLocallyNoetherian X] (M : X.Modules)
    (U : X.Opens) (hAff : IsAffineOpen U)
    (e : SheafOfModules.unit U.toScheme.ringCatSheaf ≅ M.restrict U.ι) (n : ℕ) :
    Subsingleton (cohomologyOn M (n+1) U) := by
  let _ : IsNoetherianRing Γ(X,U) :=
    IsLocallyNoetherian.component_noetherian ⟨U,hAff⟩
  let f : Spec Γ(X,U) ⟶ U.toScheme := hAff.isoSpec.inv
  let j : Spec Γ(X,U) ⟶ X := hAff.fromSpec
  let _ : IsOpenImmersion f := inferInstance
  let _ : IsOpenImmersion j := hAff.isOpenImmersion_fromSpec
  let eJ : M.restrict j ≅ SheafOfModules.unit (Spec Γ(X,U)).ringCatSheaf :=
    (Scheme.Modules.restrictFunctorComp f U.ι).app M ≪≫
      (Scheme.Modules.restrictFunctor f).mapIso e.symm ≪≫
      Scheme.Modules.restrictUnitIso f
  have hZ := actual_native_noetherian_spec_unit_succ_zero (R := Γ(X,U)) n
  have hJ : Subsingleton (Cohomology (M.restrict j) (n+1)) :=
    (Scheme.Modules.subsingleton_cohomology_congr eJ (n+1)).mpr hZ
  have hRange : j.opensRange = U := hAff.opensRange_fromSpec
  have h := actual_native_open_immersion_cohomology_succ_zero_iff j M n
  rw [hRange] at h
  exact h.mpr hJ

/-- Higher cohomology on a principal preimage in one genuinely selected
localized Rees chart. Use the same actual native two-arm data, its same
three principal denominators and frames, and the literal MV boundary. -/
private theorem markedPrincipalHigherZero
    {X Y Z : Scheme.{u}} [IsLocallyNoetherian X]
    (j : Z ⟶ X) [IsOpenImmersion j] (p : X ⟶ Y)
    (E : Y.Opens) (hRange : j.opensRange = p ⁻¹ᵁ E)
    (M : X.Modules) (P : NativeTwoArmLineData (M.restrict j))
    (s : Γ(Y,E)) (n : ℕ) :
    Subsingleton (cohomologyOn M (n+2) (p ⁻¹ᵁ Y.basicOpen s)) := by
  let _ : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian j
  let q : Z ⟶ Y := j ≫ p
  have ht : q ⁻¹ᵁ E = ⊤ := by
    change (j ≫ p) ⁻¹ᵁ E = ⊤
    rw [Scheme.Hom.comp_preimage, ← hRange, j.preimage_opensRange]
  let N := M.restrict j
  have hCov : P.U ⊔ P.V = q ⁻¹ᵁ E := P.cov.trans ht.symm
  let W := P.U ⊓ P.V
  let hu : P.U ≤ q ⁻¹ᵁ E := (show P.U ≤ P.U ⊔ P.V from le_sup_left).trans hCov.le
  let hv : P.V ≤ q ⁻¹ᵁ E := (show P.V ≤ P.U ⊔ P.V from le_sup_right).trans hCov.le
  let a := q.appLE E P.U hu s
  let b := q.appLE E P.V hv s
  let c := q.appLE E W (inf_le_left.trans hu) s
  let U' := Z.basicOpen a
  let V' := Z.basicOpen b
  let W' := Z.basicOpen c
  have hG : U' ⊔ V' = q ⁻¹ᵁ Y.basicOpen s ∧ W' = U' ⊓ V' ∧
      IsAffineOpen U' ∧ IsAffineOpen V' ∧ IsAffineOpen W' ∧
      Nonempty (SheafOfModules.unit U'.toScheme.ringCatSheaf ≅ N.restrict U'.ι) ∧
      Nonempty (SheafOfModules.unit V'.toScheme.ringCatSheaf ≅ N.restrict V'.ι) ∧
      Nonempty (SheafOfModules.unit W'.toScheme.ringCatSheaf ≅ N.restrict W'.ι) :=
    actual_native_two_arm_principal_framed_cover_on_same_iso q E s N N (Iso.refl N) P hCov
  obtain ⟨hCov',hOverlap,hU,hV,hW,⟨eU⟩,⟨eV⟩,⟨eW⟩⟩ := hG
  let F := (SheafOfModules.toSheaf Z.ringCatSheaf).obj N
  have hU₂ : Subsingleton (F.H' (n+2) U') := framedAffineOpenZero N U' hU eU (n+1)
  have hV₂ : Subsingleton (F.H' (n+2) V') := framedAffineOpenZero N V' hV eV (n+1)
  have hW₁ : Subsingleton (F.H' (n+1) (U' ⊓ V')) := by
    rw [← hOverlap]
    exact framedAffineOpenZero N W' hW eW n
  let sq := Opens.mayerVietorisSquare U' V'
  have hMV : Subsingleton (F.H' (n+2) (U' ⊔ V')) :=
    sq.subsingleton_H'_X₄ F (n+1) (n+2) rfl hW₁ hU₂ hV₂
  let Q := p ⁻¹ᵁ Y.basicOpen s
  have hQeq : q ⁻¹ᵁ Y.basicOpen s = j ⁻¹ᵁ Q := by
    change (j ≫ p) ⁻¹ᵁ Y.basicOpen s = j ⁻¹ᵁ Q
    rw [Scheme.Hom.comp_preimage]
  have hLocal : Subsingleton (cohomologyOn N (n+2) (j ⁻¹ᵁ Q)) := by
    rw [← hQeq, ← hCov']
    exact hMV
  have hQ : Q ≤ j.opensRange :=
    (p.preimage_mono (Y.basicOpen_le s)).trans hRange.ge
  exact (actual_native_open_immersion_cohomologyOn_preimage_succ_zero_iff
    j M Q hQ (n+1)).mpr hLocal

theorem actual_selected_vertical_native_principal_acyclic_basis
    {X Y Y₀ S P : Scheme.{u}} [IsIntegral X] [IsIntegral Y] [IsLocallyNoetherian X]
    (p : X ⟶ Y) (b : X ⟶ Y₀) (d : Y₀ ⟶ S) (w : Y₀ ⟶ P) (r : Y ⟶ P)
    (hOver : b ≫ w = p ≫ r)
    (D₀ : S.Modules) (H L : Y₀.Modules) (T : P.Modules)
    (e₀ : D₀ ≅ SheafOfModules.unit S.ringCatSheaf)
    (eL : L ≅ TauCeti.SheafOfModules.tensorProduct Y₀.sheaf ((Scheme.Modules.pullback d).obj D₀)
      (TauCeti.SheafOfModules.tensorProduct Y₀.sheaf H ((Scheme.Modules.pullback w).obj T)))
    (M : X.Modules) (eM : M ≅ (Scheme.Modules.pullback b).obj L)
    (hM : HasNativeCofinalFrames M)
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
    ∃ E : Y → Y.Opens, (∀ y, IsAffineOpen (E y)) ∧ (∀ y, y ∈ E y) ∧
      (⨆ y, E y) = ⊤ ∧
      let V : (Σ y : Y, Γ(Y,E y)) → Y.Opens := fun a => Y.basicOpen a.2
      Opens.IsBasis (Set.range V) ∧
        ∀ a q, Subsingleton (cohomologyOn M (q+1) (p ⁻¹ᵁ V a)) := by
  classical
  let C := nativeGenericLineResolutionRow M
  have hC : C.ShortExact := actual_native_generic_line_resolution_shortExact M hM
  have hAt (y : Y) : ∃ E : Y.Opens, IsAffineOpen E ∧ y ∈ E ∧
      ∀ (s : Γ(Y,E)) (q : ℕ), Subsingleton (cohomologyOn M (q+1) (p ⁻¹ᵁ Y.basicOpen s)) := by
    have hy : y ∈ W ⊔ (⨆ i, (u i).opensRange) := hCover.symm ▸ Opens.mem_top y
    rcases Opens.mem_sup.mp hy with hy | hy
    · obtain ⟨E,hE,hyE,hLocal⟩ :=
        actual_selected_off_center_principal_framed_witness p W off hOff C hC hM y hy
      refine ⟨E,hE,hyE,?_⟩
      intro s q
      obtain ⟨hAff,⟨e⟩,hLift⟩ := hLocal s
      cases q with
      | zero =>
        exact actual_native_generic_line_HOne_on_of_lift M hM (p ⁻¹ᵁ Y.basicOpen s) hLift
      | succ q =>
        exact framedAffineOpenZero M (p ⁻¹ᵁ Y.basicOpen s) hAff e (q+1)
    · obtain ⟨i,hi⟩ := Opens.mem_iSup.mp hy
      obtain ⟨a,rfl⟩ := Scheme.Hom.mem_opensRange.mp hi
      obtain ⟨g,hOpen,hE,hyE,hRange,⟨frames⟩,hLift⟩ :=
        actual_selected_marked_principal_framed_witness p b d w r hOver D₀ H L T e₀ eL C hC eM
          I hW (J i) (hx i 0) (hx i 1) (hJ i) (x i) (hx i) (hxJ i) (u i) (l i) (hChart i)
          (hI i) (n i) (eH i) Q hQ eT a
      let B := Localization.Away g
      let JB := (J i).map (algebraMap (A i) B)
      let f : Proj (grade JB) ⟶ Proj (grade (J i)) :=
        Proj.map (nativeFlatReesScalarGradedMap (S := B) (J i))
          (nativeFlatReesScalarGradedIrrelevant (S := B) (J i))
      let j := f ≫ l i
      let E := u i ''ᵁ PrimeSpectrum.basicOpen g
      let _ : IsOpenImmersion j := hOpen
      let arms : NativeTwoArmLineData (M.restrict j) := frames
      refine ⟨E,hE,hyE,?_⟩
      intro s q
      cases q with
      | zero =>
        exact actual_native_generic_line_HOne_on_of_lift M hM (p ⁻¹ᵁ Y.basicOpen s) (hLift s)
      | succ q =>
        exact markedPrincipalHigherZero j p E hRange M arms s q
  choose E hAff hPt hLocal using hAt
  have hCov : (⨆ y, E y) = ⊤ := top_unique fun y _ => Opens.mem_iSup.mpr ⟨y,hPt y⟩
  exact ⟨E,hAff,hPt,hCov,actual_affine_cover_principal_basis E hAff hCov,
    fun a q => hLocal a.1 a.2 q⟩

end
end BiranII.NativeSelectedVerticalPrincipalAcyclicBasis
