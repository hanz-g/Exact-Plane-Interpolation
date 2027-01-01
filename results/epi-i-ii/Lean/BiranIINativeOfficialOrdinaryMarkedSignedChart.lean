import BiranIINativeOfficialOrdinaryMarkedWeightedSections
import BiranIINativeFlatPulledWeightedIdeal
import BiranIINativeOpenExceptionalTwist
import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Pullback
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.TensorProduct
import TauCeti.AlgebraicGeometry.Blowup.EffectiveCartier
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.TensorProduct

/-! The exact original ordinary finite marked blowup. On the SAME actual
pruned native Rees chart at the given original mark j, the own exceptional
ideal has class O(1); each other marked exceptional ideal is trivial.
Consequently arbitrary signed weights restrict on that chart to O(n_j).
The original etale coordinates and the true mark residue arrow are
returned with the same chart, for the actual exceptional fibre consumer. -/
namespace BiranII.NativeOfficialOrdinaryMarkedSignedChart
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace reesAlgebra
open AlgebraicGeometry.Scheme.Modules Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open BiranII.OriginalSurfaceAffineLabel BiranII.OriginalSurfaceMarkedCoordinateRoster
open BiranII.NativeOrdinaryMarkedReesWeightedImage BiranII.SecondCenterDisjointIdealBaseChange
open BiranII.OriginalFirstNativeExceptionalIdealSheaf
open BiranII.NativeFlatPulledWeightedIdeal BiranII.NativeOpenExceptionalTwist
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u w
variable {k : Type u} [Field k] {Y : Scheme.{u}}
variable (π : Y ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 2 π] [IsSeparated π]
variable {ι : Type w} [Fintype ι] (m : ι → (Spec (CommRingCat.of k) ⟶ Y))
variable (hbase : ∀ i, m i ≫ π = 𝟙 (Spec (CommRingCat.of k)))
include π hbase

theorem actual_native_official_ordinary_marked_signed_chart
    (distinct : Function.Injective (fun i => m i (⊥ : PrimeSpectrum k))) (j : ι) :
    let I : Y.IdealSheafData := ⨅ i, (m i).ker
    let X := I.blowup
    let β := I.blowupToBase
    let E (i : ι) := (m i).ker.comap β
    ∃ (A : CommRingCat.{u}) (alg : Algebra k A),
      let _ : Algebra k A := alg
      ∃ (v : Spec A ⟶ Y) (ρ : A →ₐ[k] k) (coord : MvPolynomial (Fin 2) k →ₐ[k] A),
      IsOpenImmersion v ∧
      Spec.map (CommRingCat.ofHom ρ.toRingHom) ≫ v = m j ∧
      RingHom.ker ρ.toRingHom = Ideal.span (Set.range fun b : Fin 2 => coord (MvPolynomial.X b)) ∧
      Etale (Spec.map (CommRingCat.ofHom coord.toRingHom)) ∧
      let J : Ideal A := RingHom.ker ρ.toRingHom
      let G := reesAlgebra.grade J
      ∃ l : Proj G ⟶ X,
        IsOpenImmersion l ∧ IsPullback (Proj.toSpecCoeff G) l v β ∧
        ∃ (hCart : ∀ i, (E i).IsEffectiveCartier)
          (hTw : ∀ n : ℤ, SheafOfModules.isInvertible (Proj G) (Proj.twistingSheaf G n)),
          ∀ n : ι → ℤ, LineBundleClass.pullback l
              (∏ i, mk (hCart i).toInvertibleSheaf ^ n i) =
            mk (⟨Proj.twistingSheaf G (n j),hTw (n j)⟩ : InvertibleSheaf (Proj G)) := by
  classical
  intro I X β E
  obtain ⟨A,alg,v,hv,hOpen,owns,coord,avoid,hEtale,hKer⟩ :=
    actual_original_surface_marked_pruned_coordinate_roster π m hbase distinct
  let _ : ∀ i, Algebra k (A i) := alg
  let _ : ∀ i, IsOpenImmersion (v i) := hOpen
  let _ : Subsingleton (Spec (CommRingCat.of k)) :=
    inferInstanceAs (Subsingleton (PrimeSpectrum k))
  let _ : ∀ i, IsClosedImmersion (m i) := fun i =>
    isClosedImmersion_of_comp_eq_id π (m i) (hbase i)
  let _ : ∀ i, QuasiCompact (m i) := fun i => by
    constructor
    intro U _ _
    exact (Set.toFinite ((m i) ⁻¹' U : Set (PrimeSpectrum k))).isCompact
  let R (i : ι) : CommAlgCat.{u} k := CommAlgCat.of k (A i)
  let ρ (i : ι) : R i →ₐ[k] k := originalSurfaceAffinePointCoeff
    (v := v i) (p := m i) (π := π) (hp := owns i) (hv := hv i) (hpk := hbase i)
  let J (i : ι) : Ideal (R i) := RingHom.ker (ρ i).toRingHom
  let x (b : Fin 2) : A j := coord j (MvPolynomial.X b)
  have hxJ : Ideal.span (Set.range x) = J j := (hKer j).symm
  have hx (b : Fin 2) : x b ∈ J j := hxJ ▸ Ideal.subset_span ⟨b,rfl⟩
  have hρ (i : ι) : Spec.map (CommRingCat.ofHom (ρ i).toRingHom) ≫ v i = m i :=
    original_surface_affine_point_reads_label (v := v i) (p := m i) (π := π)
      (hp := owns i) (hv := hv i) (hpk := hbase i)
  have hSupport (i : ι) : ((m i).ker.support : Set ↥Y) = Set.range (m i) := by
    rw [Scheme.Hom.support_ker,(m i).isClosedEmbedding.isClosed_range.closure_eq]
  have hd : Pairwise (fun i t => Disjoint ((m i).ker.support : Set ↥Y)
      ((m t).ker.support : Set ↥Y)) := by
    intro i t hit
    rw [hSupport i,hSupport t]
    exact (avoid i t hit.symm).mono_left (owns i)
  have hI : I = ∏ i, (m i).ker :=
    disjoint_supported_ideal_iInf_eq_product (fun i => (m i).ker) hd
  have hOwn : EPI.Incidence.Coble.BlowCenter.sheaf (J j) = I.comap (v j) := by
    have h := actual_native_ordinary_weighted_ideal_own_chart m R v ρ hρ avoid (fun _ => 1) j
    have h₀ : (∏ t, (m t).ker).comap (v j) =
        EPI.Incidence.Coble.BlowCenter.sheaf (J j) := by
      simpa only [pow_one,EPI.Incidence.Coble.BlowCenter.sheaf,J] using h
    exact ((congrArg (fun I' : Y.IdealSheafData => I'.comap (v j)) hI).trans h₀).symm
  let l : Proj (reesAlgebra.grade (J j)) ⟶ X :=
    EPI.Incidence.Coble.BlowCenter.place (J j) I (v j) hOwn
  let _ : IsOpenImmersion l := EPI.Incidence.Coble.BlowCenter.place_open (J j) I (v j) hOwn
  have HC : IsPullback (Proj.toSpecCoeff (reesAlgebra.grade (J j))) l (v j) β :=
    EPI.Incidence.Coble.BlowCenter.square (J j) I (v j) hOwn
  have hProd : (∏ i, E i).IsEffectiveCartier := by
    change (∏ i, ((m i).ker).comap β).IsEffectiveCartier
    rw [← comap_prod,← hI]
    exact I.isEffectiveCartier_comap_blowupToBase
  have hCart (i : ι) : (E i).IsEffectiveCartier :=
    TauCeti.isEffectiveCartier_prod_iff.mp hProd i (Finset.mem_univ i)
  let wt (i t : ι) : ℕ := if t=i then 1 else 0
  let K (i : ι) : Y.IdealSheafData := ∏ t, (m t).ker ^ wt i t
  have hK (i : ι) : K i = (m i).ker := by
    classical
    unfold K
    rw [Finset.prod_eq_single_of_mem i (Finset.mem_univ i)]
    · simp [wt]
    · intro t _ ht
      simp [wt,ht]
  have hChart (i : ι) : (E i).comap l = firstNativeExceptionalIdealSheaf (J j) ^ wt i j := by
    have h := actual_native_ordinary_weighted_ideal_own_chart m R v ρ hρ avoid (wt i) j
    have h' : (K i).comap (v j) = ofIdealTop
        (((J j)^wt i j).map (Scheme.ΓSpecIso (CommRingCat.of (A j))).inv.hom) := h
    have h'' := actual_native_weighted_base_chart_exceptional_power β (K i) (J j) (v j)
      (wt i j) l HC h'
    rw [hK i] at h''
    exact h''
  let G := reesAlgebra.grade (J j)
  let xU (i : ULift.{u} (Fin 2)) : A j := x i.down
  have hxU (i : ULift.{u} (Fin 2)) : xU i ∈ J j := hx i.down
  have hRange : Set.range xU = Set.range x := by
    ext z
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨i.down,rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨⟨i⟩,rfl⟩
  have hxJU : Ideal.span (Set.range xU) = J j := by rw [hRange,hxJ]
  let f (i : ULift.{u} (Fin 2)) : reesAlgebra (J j) := monomialDegreeOne (hxU i)
  have hf (i : ULift.{u} (Fin 2)) : f i ∈ G 1 := monomialDegreeOne_mem_grade (hxU i)
  have hCov : (⨆ i, Proj.basicOpen G (f i)) = ⊤ :=
    Proj.iSup_basicOpen_eq_top G f (irrelevant_eq_span_monomialDegreeOne hxJU).le
  let hTw (n : ℤ) : SheafOfModules.isInvertible (Proj G) (Proj.twistingSheaf G n) :=
    Proj.isInvertible_twistingSheaf_of_iSup_eq_top f hf hCov n
  let T (n : ℤ) : InvertibleSheaf (Proj G) := ⟨Proj.twistingSheaf G n,hTw n⟩
  have hSelf : (E j).comap l = firstNativeExceptionalIdealSheaf (J j)^1 := by
    simpa only [wt,ite_eq_left rfl] using hChart j
  obtain ⟨eOwn⟩ := actual_native_open_exceptional_power_twist (J j) x hx hxJ l (E j) 1 hSelf
  have hOwnClass : LineBundleClass.pullback l (mk (hCart j).toInvertibleSheaf) = mk (T 1) := by
    rw [pullback_mk,mk_eq_mk_iff,InvertibleSheaf.pullback_obj_obj,
      IsEffectiveCartier.toInvertibleSheaf_obj]
    exact ⟨eOwn⟩
  have hOtherClass (i : ι) (hi : i ≠ j) :
      LineBundleClass.pullback l (mk (hCart i).toInvertibleSheaf) = 1 := by
    have hTop : (E i).comap l = ⊤ := by
      simpa only [wt,ite_eq_right hi.symm,pow_zero,one_eq_top] using hChart i
    have hC : ((E i).comap l).IsEffectiveCartier :=
      hTop.symm ▸ isEffectiveCartier_top (Proj G)
    exact ((hCart i).pullback_mk_toInvertibleSheaf hC).trans
      ((mk_toInvertibleSheaf_congr hC (isEffectiveCartier_top _) hTop).trans mk_toInvertibleSheaf_top)
  refine ⟨A j,alg j,v j,ρ j,coord j,hOpen j,hρ j,hKer j,hEtale j,l,inferInstance,HC,hCart,hTw,?_⟩
  intro n
  change (pullbackHom l) (∏ i, mk (hCart i).toInvertibleSheaf ^ n i) = mk (T (n j))
  rw [map_prod]
  simp only [pullbackHom_apply,pullback_zpow]
  rw [Finset.prod_eq_single_of_mem j (Finset.mem_univ _)]
  · rw [hOwnClass]
    exact (Proj.lineBundleClass_twistingSheaf_eq_zpow f hf hCov (n j)).symm
  · intro i _ hi
    rw [hOtherClass i hi,one_zpow]

end
end BiranII.NativeOfficialOrdinaryMarkedSignedChart
