import BiranIINativeHirzebruchPolynomialChart
import BiranIINativeHirzebruchRationalFibre
import TauCeti.AlgebraicGeometry.Pullback.Carrier

/-! Choose the actual polynomial chart numbered one, the complement
of the original zero rational mark. On the actual Hirzebruch root
this is precisely the complement of its actual zero fibre and the
actual infinity fibre is still inside that chart. -/
namespace BiranII.NativeHirzebruchRetainedPolynomialChart
open AlgebraicGeometry CategoryTheory TopologicalSpace Polynomial
open AlgebraicGeometry.Scheme.Modules Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open BiranII.NativeHirzebruchSmoothRuling BiranII.NativeHirzebruchIntegralRuling
open BiranII.NativeHirzebruchPolynomialChart BiranII.NativeProjectiveLineRulingFibres
open BiranII.NativeHirzebruchFibreEuler
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_zero_section_range_compl_chart_one (k : Type u) [Field k] :
    Set.range (nativeRulingZeroSection k) = (Set.range (projectiveLine.polynomialChartι k 1))ᶜ := by
  have hzero : Set.range (Spec.map (CommRingCat.ofHom (evalRingHom (0:k)))) =
      {q : Spec (.of (Polynomial k)) | Polynomial.X ∈ q.asIdeal} := by
    change Set.range (PrimeSpectrum.comap (evalRingHom (0:k))) =
      {q : PrimeSpectrum (Polynomial k) | Polynomial.X ∈ q.asIdeal}
    exact Polynomial.range_comap_evalRingHom_zero k
  ext x
  constructor
  · rintro ⟨y,rfl⟩ hy
    have ht := (Set.ext_iff.mp hzero _).mp ⟨y,rfl⟩
    exact (projectiveLine.polynomialChartι_mem_range_iff k 0 _).mp
      (by simpa only [nativeRulingZeroSection, Scheme.Hom.comp_apply,
        show (0 : Fin 2).rev = 1 from rfl] using hy) ht
  · intro hx
    have hc : x ∈ Set.range (projectiveLine.polynomialChartι k 0) ∪
        Set.range (projectiveLine.polynomialChartι k 1) := by
      rw [projectiveLine.range_polynomialChartι_union_range_polynomialChartι]
      trivial
    obtain ⟨q,rfl⟩ := hc.resolve_right hx
    have hq : Polynomial.X ∈ q.asIdeal := not_not.mp (fun hn =>
      hx ((projectiveLine.polynomialChartι_mem_range_iff k 0 q).mpr hn))
    obtain ⟨r,hr⟩ := (Set.ext_iff.mp hzero q).mpr hq
    exact ⟨r,by simp only [nativeRulingZeroSection, Scheme.Hom.comp_apply,hr]⟩

theorem actual_native_hirzebruch_retained_polynomial_chart
    (k : Type u) [Field k] (h : ℕ) :
    let P := projectiveLine k
    let X := nativeHirzebruchSurface k h
    let π := nativeHirzebruchRuling k h
    let p : P ⟶ Spec (.of k) := P ↘ Spec (.of k)
    let I := (nativeRulingZeroSection k).ker.comap π
    let R := Polynomial k
    let g := Spec.map (CommRingCat.ofHom (evalRingHom (0:k)))
    let q : projectiveLine k ⟶ projectiveLine R :=
      @projectiveLine.baseChangeProjection R _ k _ (Spec.preimage g).hom.toAlgebra
    ∃ j : projectiveLine R ⟶ X,
      IsOpenImmersion j ∧
      Set.range j = (I.support.compl : Set X) ∧
      IsPullback (projectiveLine R ↘ Spec (.of R)) j
        (projectiveLine.polynomialChartι k 1) π ∧
      IsClosedImmersion (q ≫ j) ∧
      (q ≫ j) ≫ (π ≫ p) = p ∧
      ∃ hK : (q ≫ j).ker.IsEffectiveCartier,
        (mk hK.toInvertibleSheaf)⁻¹ = nativeHirzebruchFibreClass k h := by
  classical
  intro P X π p I R g q
  let _ : IsIntegral X := (actual_native_hirzebruch_integral_ruling k h).1
  let _ : IsDominant π := (actual_native_hirzebruch_integral_ruling k h).2.2.1
  obtain ⟨j,H⟩ := actual_native_hirzebruch_polynomial_chart k h 1
  let v := projectiveLine.polynomialChartι k 1
  let Z := projectiveLine R
  let pR : Z ⟶ Spec (.of R) := Z ↘ Spec (.of R)
  have hJ : IsPullback pR j v π := H
  let _ : IsOpenImmersion v :=
    inferInstanceAs (IsOpenImmersion (projectiveLine.polynomialChartι k 1))
  let _ : IsOpenImmersion j :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback hJ inferInstance
  let m₀ := nativeRulingZeroSection k
  have hm₀ : m₀ ≫ p = 𝟙 (Spec (.of k)) := actual_native_ruling_zero_section_over k
  let _ : IsClosedImmersion m₀ := m₀.isClosedImmersion_of_comp_eq_id hm₀
  have hSupp : (m₀.ker.support : Set P) = Set.range m₀ :=
    m₀.support_ker.trans m₀.isClosedEmbedding.isClosed_range.closure_eq
  have hRange : Set.range j = (I.support.compl : Set X) := by
    rw [Scheme.Pullback.range_snd_of_isPullback hJ]
    change π ⁻¹' Set.range v = ((m₀.ker.comap π).support : Set X)ᶜ
    rw [support_comap,Closeds.coe_preimage,hSupp]
    change π ⁻¹' Set.range v = (π ⁻¹' Set.range m₀)ᶜ
    rw [←Set.preimage_compl]
    change π ⁻¹' Set.range v = π ⁻¹' (Set.range (nativeRulingZeroSection k))ᶜ
    rw [actual_native_zero_section_range_compl_chart_one,compl_compl]
  have hBC : IsPullback q p pR g :=
    (projectiveLine.isPullback_baseChangeProjection_of_spec R g).flip
  let t := projectiveLine.infinitySection k
  have ht : t ≫ p = 𝟙 (Spec (.of k)) := projectiveLine.infinitySection_over k
  let _ : IsClosedImmersion t := t.isClosedImmersion_of_comp_eq_id ht
  let z : P ⟶ X := q ≫ j
  have hZ : IsPullback z p π t := hBC.paste_horiz hJ.flip
  have hClosed : IsClosedImmersion z :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback hZ.flip inferInstance
  let _ : IsClosedImmersion z := hClosed
  have hOver : z ≫ (π ≫ p) = p := by
    rw [← Category.assoc,hZ.w,Category.assoc,ht,Category.comp_id]
  let J := t.ker.comap π
  obtain ⟨_hI,hJCart,_hSep,_eI,⟨eJ⟩,_⟩ :=
    actual_native_projective_line_two_ruling_fibres k π
  have hKer : z.ker = J := ker_eq_comap_of_isPullback t hZ
  let hK : z.ker.IsEffectiveCartier := hKer.symm ▸ hJCart
  let Q : InvertibleSheaf P :=
    ⟨Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin 2 → k)) (-1),
      inferInstance⟩
  let M := (InvertibleSheaf.pullback π).obj Q
  let F := nativeHirzebruchFibreClass k h
  have hQ : mk Q = (projectiveLine.twistingSheafClass k 1)^(-1:ℤ) :=
    projectiveLine.lineBundleClass_twistingSheaf_eq_zpow k (-1)
  have hM : mk M = F^(-1:ℤ) := by
    change mk ((InvertibleSheaf.pullback π).obj Q) =
      (LineBundleClass.pullback π (projectiveLine.twistingSheafClass k 1))^(-1:ℤ)
    rw [←pullback_mk,hQ,pullback_zpow]
  have hJClass : mk hJCart.toInvertibleSheaf = mk M :=
    mk_eq_mk_iff.mpr ⟨eqToIso hJCart.toInvertibleSheaf_obj ≪≫ eJ.symm⟩
  have hKClass : mk hK.toInvertibleSheaf = mk hJCart.toInvertibleSheaf := by
    have hSheaf : z.ker.sheaf = J.sheaf :=
      congrArg (fun K : X.IdealSheafData => K.sheaf) hKer
    exact mk_eq_mk_iff.mpr ⟨eqToIso hK.toInvertibleSheaf_obj ≪≫
      eqToIso hSheaf ≪≫ eqToIso hJCart.toInvertibleSheaf_obj.symm⟩
  have hF : (mk hK.toInvertibleSheaf)⁻¹ = F := by
    rw [hKClass,hJClass,hM,zpow_neg_one,inv_inv]
  exact ⟨j,inferInstance,hRange,hJ,hClosed,hOver,hK,hF⟩

end
end BiranII.NativeHirzebruchRetainedPolynomialChart
