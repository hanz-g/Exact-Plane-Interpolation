import BiranIINativeRankTwoProjectiveTwistChart
import BiranIINativeHirzebruchRationalFibre
import BiranIINativeHirzebruchSectionEuler
import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.Restriction

/-! The original zero ruling fibre of the actual F_h has tautological
degree one. Use the same actual zero section m, the same kernel
ideal m.ker.comap π, and an actual affine basis comparison preserving
the twisting class. The resulting Cartier curve is the actual
rational fibre and not another divisor. -/
namespace BiranII.NativeHirzebruchTautologicalFibre
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry.Scheme.Modules Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open TauCeti.AlgebraicGeometry.Chow TauCeti.AlgebraicGeometry.ProjectiveBundles
open BiranII.NativeHirzebruchSmoothRuling BiranII.NativeHirzebruchIntegralRuling
open BiranII.NativeHirzebruchProjectivity BiranII.NativeHirzebruchCartierSection
open BiranII.NativeRankTwoProjectiveBundleCharts BiranII.NativeProjectiveLineRulingFibres
open BiranII.NativeHirzebruchFibreEuler BiranII.NativeHirzebruchRationalFibre
open BiranII.NativeRankTwoProjectiveTwistChart
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_hirzebruch_tautological_fibre_pairing
    (k : Type u) [Field k] (h : ℕ) :
    let X := nativeHirzebruchSurface k h
    let _ : X.Over (Spec (.of k)) :=
      ⟨nativeHirzebruchRuling k h ≫ (projectiveLine k ↘ Spec (.of k))⟩
    let T := mk (projectiveBundle.twistingSheaf (projectiveLine k) (nativeHirzebruchBundle k h).obj 1)
    classIntersectionNumber k X (nativeHirzebruchFibreClass k h) T = 1 := by
  classical
  intro X ov T
  let _ : X.Over (Spec (.of k)) := ov
  let _ : X.IsProjectiveOver k := actual_native_hirzebruch_projective k h
  let _ : IsProper (X ↘ Spec (.of k)) :=
    (actual_native_hirzebruch_smooth_proper_ruling k h).2.2.2
  let _ : IsIntegral X := (actual_native_hirzebruch_integral_ruling k h).1
  let _ : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x) :=
    (actual_native_hirzebruch_factorial_dimension k h).1
  let P := projectiveLine k
  let π : X ⟶ P := nativeHirzebruchRuling k h
  let p : P ⟶ Spec (.of k) := P ↘ Spec (.of k)
  let m := nativeRulingZeroSection k
  let I := m.ker.comap π
  obtain ⟨hI,_e,_hPB,_hO,hF⟩ := actual_native_hirzebruch_rational_fibre k h
  let E := nativeHirzebruchRankTwo k h
  let F := nativeHirzebruchBundle k h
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
  obtain ⟨j,hChart,hTw⟩ := actual_native_rank_two_projective_twist_cartesian_chart F V b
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
  let _ : Algebra R k := (Spec.preimage φ).hom.toAlgebra
  let bR : P ⟶ projectiveLine R := projectiveLine.baseChangeProjection R k
  have hBC : IsPullback bR p q φ :=
    (projectiveLine.isPullback_baseChangeProjection_of_spec R φ).flip
  let iR : P ⟶ X := bR ≫ j
  have HC : IsPullback iR p π (φ ≫ v) := hBC.paste_horiz hChart'.flip
  have H : IsPullback iR p π m := hφ ▸ HC
  let _ : IsClosedImmersion iR :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback H.flip inferInstance
  have hK : iR.ker = I := ker_eq_comap_of_isPullback m H
  let hCart : iR.ker.IsEffectiveCartier := hK.symm ▸ hI
  have hSheaf : iR.ker.sheaf = I.sheaf :=
    congrArg (fun J : X.IdealSheafData => J.sheaf) hK
  have hc : mk hCart.toInvertibleSheaf = mk hI.toInvertibleSheaf :=
    mk_eq_mk_iff.mpr ⟨eqToIso hCart.toInvertibleSheaf_obj ≪≫
      eqToIso hSheaf ≪≫ eqToIso hI.toInvertibleSheaf_obj.symm⟩
  have hFC : (mk hCart.toInvertibleSheaf)⁻¹ = nativeHirzebruchFibreClass k h := by
    rw [hc]
    exact hF
  have hGround : p = iR ≫ (X ↘ Spec (.of k)) := by
    change p = iR ≫ (π ≫ p)
    symm
    rw [← Category.assoc,H.w,Category.assoc,hm,Category.comp_id]
  have hDimP : topologicalKrullDim P ≤ 1 := (Scheme.IsCurveOver.topologicalKrullDim_eq_one k).le
  have hT : LineBundleClass.pullback iR T = projectiveLine.twistingSheafClass k 1 := by
    have hJ : LineBundleClass.pullback j T = projectiveLine.twistingSheafClass R 1 := hTw
    calc
      _ = LineBundleClass.pullback bR (LineBundleClass.pullback j T) :=
        (LineBundleClass.pullback_comp bR j T).symm
      _ = LineBundleClass.pullback bR (projectiveLine.twistingSheafClass R 1) :=
        congrArg (LineBundleClass.pullback bR) hJ
      _ = _ := projectiveLine.pullback_twistingSheafClass_baseChangeProjection R k 1
  have hDeg : LineBundleClass.intersectionNumber k iR T = 1 := by
    rw [LineBundleClass.intersectionNumber_def,hT]
    exact projectiveLine.eulerDegree_twistingSheafClass k 1
  rw [← hFC]
  exact (classIntersectionNumber_inv_mk_ker k iR hGround hCart hDimP T).trans hDeg

end
end BiranII.NativeHirzebruchTautologicalFibre
