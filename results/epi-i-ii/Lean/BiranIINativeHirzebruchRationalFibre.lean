import BiranIINativeRankTwoProjectiveBundleCharts
import BiranIINativeProjectiveLineRulingFibres
import BiranIINativeHirzebruchFibreEuler

/-! The actual zero fibre of the literal native Hirzebruch ruling
is P¹ over k, as a scheme and on its own closed Cartier ideal.
Choose an actual affine trivialization of the original rank-two
bundle containing the zero mark. Base-change the actual Cartesian
P¹ chart along the actual point lift, then identify the kernel.
The line class is the actual ruling fibre, not a numerical curve. -/
namespace BiranII.NativeHirzebruchRationalFibre
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry.Scheme.Modules Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open TauCeti.AlgebraicGeometry.ProjectiveBundles
open BiranII.NativeHirzebruchSmoothRuling BiranII.NativeHirzebruchIntegralRuling
open BiranII.NativeRankTwoProjectiveBundleCharts BiranII.NativeProjectiveLineRulingFibres
open BiranII.NativeHirzebruchFibreEuler
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_hirzebruch_rational_fibre
    (k : Type u) [Field k] (h : ℕ) :
    let P := projectiveLine k
    let _X := nativeHirzebruchSurface k h
    let π := nativeHirzebruchRuling k h
    let p : P ⟶ Spec (.of k) := P ↘ Spec (.of k)
    let m := nativeRulingZeroSection k
    let I := m.ker.comap π
    ∃ (hI : I.IsEffectiveCartier) (e : P ≅ I.subscheme),
      IsPullback (e.hom ≫ I.subschemeι) p π m ∧
      e.hom ≫ (I.subschemeι ≫ (π ≫ p)) = p ∧
      (mk hI.toInvertibleSheaf)⁻¹ = nativeHirzebruchFibreClass k h := by
  classical
  intro P X π p m I
  let E := nativeHirzebruchRankTwo k h
  let F := nativeHirzebruchBundle k h
  let _ : IsIntegral X := (actual_native_hirzebruch_integral_ruling k h).1
  let _ : IsDominant π := (actual_native_hirzebruch_integral_ruling k h).2.2.1
  let _ : IsProper p := inferInstanceAs (IsProper (projectiveLine k ↘ Spec (.of k)))
  have hm : m ≫ p = 𝟙 (Spec (.of k)) := actual_native_ruling_zero_section_over k
  let _ : IsClosedImmersion m := m.isClosedImmersion_of_comp_eq_id hm
  let _ : Subsingleton (Spec (.of k)) := inferInstanceAs (Subsingleton (PrimeSpectrum k))
  obtain ⟨D,hD,hBasis⟩ := actual_native_fixed_rank_two_affine_bases E
  let z : P := m (⊥ : PrimeSpectrum k)
  have hz : z ∈ (⨆ y,D y) := by rw [hD]; trivial
  obtain ⟨y,hy⟩ := Opens.mem_iSup.mp hz
  obtain ⟨U,hU,hzU,hUD⟩ := exists_isAffineOpen_mem_and_subset hy
  let V : P.affineOpens := ⟨U,hU⟩
  let R := Γ(P,V.val)
  let v : Spec R ⟶ P := V.property.fromSpec
  let _ : IsOpenImmersion v := IsAffineOpen.isOpenImmersion_fromSpec V.property
  obtain ⟨b⟩ := hBasis y V hUD
  obtain ⟨j,hChart⟩ := actual_native_rank_two_projective_bundle_cartesian_chart F V b
  let q : projectiveLine R ⟶ Spec R :=
    TauCeti.SymmetricAlgebra.projToSpec R (Fin 2 → R)
  have hChart' : IsPullback q j v π := hChart
  have hRange : Set.range m ⊆ Set.range v := by
    rintro _ ⟨w,rfl⟩
    have hw : w = (⊥ : PrimeSpectrum k) := Subsingleton.elim _ _
    rw [hw]
    change z ∈ Set.range V.property.fromSpec
    rw [V.property.range_fromSpec]
    exact hzU
  let φ : Spec (.of k) ⟶ Spec R := IsOpenImmersion.lift v m hRange
  have hφ : φ ≫ v = m := IsOpenImmersion.lift_fac v m hRange
  let bR : P ⟶ projectiveLine R :=
    @projectiveLine.baseChangeProjection R _ k _ (Spec.preimage φ).hom.toAlgebra
  have hBC : IsPullback bR p q φ :=
    (projectiveLine.isPullback_baseChangeProjection_of_spec R φ).flip
  let iR : P ⟶ X := bR ≫ j
  have HC : IsPullback iR p π (φ ≫ v) := hBC.paste_horiz hChart'.flip
  have H : IsPullback iR p π m := hφ ▸ HC
  let _ : IsClosedImmersion iR :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback H.flip inferInstance
  have hK : iR.ker = I := ker_eq_comap_of_isPullback m H
  let iI := I.subschemeι
  have hKI : iR.ker = iI.ker := hK.trans I.ker_subschemeι.symm
  let t : P ⟶ I.subscheme := IsClosedImmersion.lift iI iR hKI.ge
  have ht : t ≫ iI = iR := IsClosedImmersion.lift_fac iI iR hKI.ge
  let _ : IsIso t := IsClosedImmersion.isIso_of_ker_eq iR iI t ht hKI
  let e : P ≅ I.subscheme := asIso t
  have hP : IsPullback (e.hom ≫ I.subschemeι) p π m := by
    change IsPullback (t ≫ iI) p π m
    rw [ht]
    exact H
  have hOver : e.hom ≫ (I.subschemeι ≫ (π ≫ p)) = p := by
    change t ≫ (iI ≫ (π ≫ p)) = p
    rw [← Category.assoc,ht,← Category.assoc,H.w,Category.assoc,hm,Category.comp_id]
  obtain ⟨hI,_hJ,_hSep,⟨eI⟩,_hEI,_hEJ⟩ :=
    actual_native_projective_line_two_ruling_fibres k π
  let Q : InvertibleSheaf P :=
    ⟨Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin 2 → k)) (-1),
      inferInstance⟩
  let M := (InvertibleSheaf.pullback π).obj Q
  let Fclass := nativeHirzebruchFibreClass k h
  have hQ : mk Q = (projectiveLine.twistingSheafClass k 1)^(-1:ℤ) :=
    projectiveLine.lineBundleClass_twistingSheaf_eq_zpow k (-1)
  have hM : mk M = Fclass^(-1:ℤ) := by
    change mk ((InvertibleSheaf.pullback π).obj Q) =
      (LineBundleClass.pullback π (projectiveLine.twistingSheafClass k 1))^(-1:ℤ)
    rw [←pullback_mk,hQ,pullback_zpow]
  have hIClass : mk hI.toInvertibleSheaf = mk M :=
    mk_eq_mk_iff.mpr ⟨eqToIso hI.toInvertibleSheaf_obj ≪≫ eI.symm⟩
  have hIF : (mk hI.toInvertibleSheaf)⁻¹ = Fclass := by
    rw [hIClass,hM,zpow_neg_one,inv_inv]
  exact ⟨hI,e,hP,hOver,hIF⟩

end
end BiranII.NativeHirzebruchRationalFibre
