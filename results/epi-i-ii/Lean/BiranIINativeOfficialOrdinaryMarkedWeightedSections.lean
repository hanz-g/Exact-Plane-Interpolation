import BiranIIOriginalSurfaceMarkedCoordinateRoster
import BiranIINativeOrdinaryMarkedReesWeightedImage
import BiranIISecondCenterDisjointIdealBaseChange
import EPI.SeamBlowCenterSquare
import TauCeti.AlgebraicGeometry.Blowup.Restriction
import TauCeti.AlgebraicGeometry.IdealSheaf.Product
import BiranIINativeWeightedLineDirectImage
import BiranIINativeIsoGroundGlobalSections

/-! Direct weighted ideal contraction and native Γ on the literal
OFFICIAL ordinary blowup of the original finite distinct rational
marks on a smooth surface. One actual pruned affine étale roster
supplies the genuine Cartesian Rees charts of this same official
blowup for EVERY weight. The same base ideal and canonical
blowup projection are unchanged across all the adjacency tests. -/
namespace BiranII.NativeOfficialOrdinaryMarkedWeightedSections
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry.Scheme.Modules Scheme.IdealSheafData
open BiranII.OriginalSurfaceAffineLabel BiranII.OriginalSurfaceMarkedCoordinateRoster
open BiranII.NativeOrdinaryMarkedReesWeightedImage
open BiranII.SecondCenterDisjointIdealBaseChange
open BiranII.NativeIdealDirectImage BiranII.NativeWeightedLineDirectImage
open BiranII.NativePushforwardGlobalSectionsCokernel BiranII.NativeIsoGroundGlobalSections
open EPI.ActualOpenDualFrame EPI.ActualSiteTensorSection
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u w
variable {k : Type u} [Field k] {Y : Scheme.{u}}
variable (π : Y ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 2 π] [IsSeparated π]
variable {ι : Type w} [Fintype ι] (m : ι → (Spec (CommRingCat.of k) ⟶ Y))
variable (hbase : ∀ i, m i ≫ π = 𝟙 (Spec (CommRingCat.of k)))
include π hbase

/-- The canonical ordinary blowup, not a parameter-family strict
surface or its replacement. All weights contract to the literal same
finite labelled product ideals; the native inclusion diagram holds. -/
theorem actual_native_official_ordinary_marked_weighted_image_all
    (distinct : Function.Injective (fun i => m i (⊥ : PrimeSpectrum k))) :
    let I : Y.IdealSheafData := ⨅ i, (m i).ker
    let β := I.blowupToBase
    ∀ n : ι → ℕ,
      let K : Y.IdealSheafData := ∏ i, (m i).ker ^ n i
      let H := K.comap β
      IsProper β ∧ IsIso (nativeStructureDirectImage β) ∧ H.map β = K ∧
        ∃ E : (pushforward β).obj H.sheaf ≅ K.sheaf,
          E.hom ≫ K.sheafι ≫ nativeStructureDirectImage β =
            (pushforward β).map H.sheafι := by
  classical
  intro I β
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
  have hρ (i : ι) : Spec.map (CommRingCat.ofHom (ρ i).toRingHom) ≫ v i = m i :=
    original_surface_affine_point_reads_label (v := v i) (p := m i) (π := π)
      (hp := owns i) (hv := hv i) (hpk := hbase i)
  have hSupport (i : ι) : ((m i).ker.support : Set ↥Y) = Set.range (m i) := by
    rw [Scheme.Hom.support_ker,(m i).isClosedEmbedding.isClosed_range.closure_eq]
  have hd : Pairwise (fun i j => Disjoint ((m i).ker.support : Set ↥Y)
      ((m j).ker.support : Set ↥Y)) := by
    intro i j hij
    rw [hSupport i,hSupport j]
    exact (avoid i j hij.symm).mono_left (owns i)
  have hI : I = ∏ i, (m i).ker :=
    disjoint_supported_ideal_iInf_eq_product (fun i => (m i).ker) hd
  have hSupp : (I.support : Set ↥Y) = ⋃ i, Set.range (m i) := by
    rw [hI,coe_support_prod]
    simp only [hSupport]
  have hOwn (i : ι) : EPI.Incidence.Coble.BlowCenter.sheaf (J i) = I.comap (v i) := by
    have h := actual_native_ordinary_weighted_ideal_own_chart m R v ρ hρ avoid (fun _ => 1) i
    have h₀ : (∏ j, (m j).ker).comap (v i) =
        EPI.Incidence.Coble.BlowCenter.sheaf (J i) := by
      simpa only [pow_one,EPI.Incidence.Coble.BlowCenter.sheaf,J] using h
    exact ((congrArg (fun L : Y.IdealSheafData => L.comap (v i)) hI).trans h₀).symm
  let l (i : ι) : Proj (reesAlgebra.grade (J i)) ⟶ I.blowup :=
    EPI.Incidence.Coble.BlowCenter.place (J i) I (v i) (hOwn i)
  let _ : ∀ i, IsOpenImmersion (l i) := fun i =>
    EPI.Incidence.Coble.BlowCenter.place_open (J i) I (v i) (hOwn i)
  have HC (i : ι) : IsPullback (Proj.toSpecCoeff (reesAlgebra.grade (J i))) (l i) (v i) β :=
    EPI.Incidence.Coble.BlowCenter.square (J i) I (v i) (hOwn i)
  let W : Y.Opens := I.support.compl
  let _ : IsIso (β ∣_ W) := I.isIso_blowupToBase_restrict_compl_support
  let E : W.toScheme ≅ (β ⁻¹ᵁ W).toScheme := (asIso (β ∣_ W)).symm
  let off : W.toScheme ⟶ I.blowup := E.hom ≫ (β ⁻¹ᵁ W).ι
  have he : E.hom ≫ (β ∣_ W) = 𝟙 W.toScheme := (asIso (β ∣_ W)).inv_hom_id
  have HO : IsPullback (𝟙 W.toScheme) off W.ι β := by
    refine (isPullback_morphismRestrict β W).of_iso' E (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (he.trans (Category.id_comp _).symm) ?_ ?_ ?_
    · exact (Category.comp_id _).symm
    · exact (Category.id_comp _).trans (Category.comp_id _).symm
    · exact (Category.id_comp _).trans (Category.comp_id _).symm
  have hW (i : ι) : Disjoint (Set.range W.ι) (Set.range (m i)) := by
    apply Set.disjoint_left.mpr
    rintro x ⟨z,rfl⟩ hx
    have hz : W.ι z ∈ (W : Set ↥Y) := z.property
    change W.ι z ∉ (I.support : Set ↥Y) at hz
    exact hz (hSupp.symm ▸ Set.mem_iUnion.mpr ⟨i,hx⟩)
  have hCov : W ⊔ (⨆ i, (v i).opensRange) = ⊤ := by
    apply top_unique
    intro x _
    by_cases hx : x ∈ W
    · exact Opens.mem_sup.mpr (Or.inl hx)
    · have hs : x ∈ (I.support : Set ↥Y) := by
        change ¬ x ∉ (I.support : Set ↥Y) at hx
        exact not_not.mp hx
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hSupp ▸ hs)
      exact Opens.mem_sup.mpr (Or.inr (Opens.mem_iSup.mpr ⟨i,owns i hi⟩))
  intro n
  exact actual_native_ordinary_marked_rees_weighted_image β m R v ρ hρ avoid
    coord hKer hEtale W off HO hW l HC hCov n

/-- Actual global sections on the SAME official blowup for every
original labelled weight. A finite base weighted Γ transfers to the
actual weighted line, with equal finite rank. No cohomological
upper bound or matrix-rank premise is introduced. -/
theorem actual_native_official_ordinary_marked_weighted_sections_all
    (distinct : Function.Injective (fun i => m i (⊥ : PrimeSpectrum k)))
    (Q : Y.Modules) (hQ : HasNativeCofinalFrames Q) :
    let I : Y.IdealSheafData := ⨅ i, (m i).ker
    let β := I.blowupToBase
    let _ : Y.Over (Spec (CommRingCat.of k)) := ⟨π⟩
    let _ : I.blowup.Over (Spec (CommRingCat.of k)) := ⟨β ≫ π⟩
    ∀ n : ι → ℕ,
      let K : Y.IdealSheafData := ∏ i, (m i).ker ^ n i
      let H := K.comap β
      let L := siteTensor ((Scheme.Modules.pullback β).obj Q) H.sheaf
      let Lbase := siteTensor Q K.sheaf
      Nonempty (Γ(L,⊤) ≃ₗ[k] Γ(Lbase,⊤)) ∧
      Module.finrank k Γ(L,⊤) = Module.finrank k Γ(Lbase,⊤) ∧
      (Module.Finite k Γ(Lbase,⊤) → Module.Finite k Γ(L,⊤)) := by
  intro I β overY overX n K H L Lbase
  let _ : Y.Over (Spec (CommRingCat.of k)) := overY
  let _ : I.blowup.Over (Spec (CommRingCat.of k)) := overX
  let _ : β.IsOver (Spec (CommRingCat.of k)) := ⟨rfl⟩
  obtain ⟨_,_,_,eH,_⟩ := actual_native_official_ordinary_marked_weighted_image_all π m hbase distinct n
  obtain ⟨eL⟩ := actual_native_weighted_line_direct_image β Q H K L hQ (Iso.refl _) eH
  let e := (nativeActualPushforwardGlobalSectionsEquiv k β L).symm.trans
    (nativeActualModuleIsoGroundSections k eL)
  exact ⟨⟨e⟩,e.finrank_eq,fun hFin => by
    let _ : Module.Finite k Γ(Lbase,⊤) := hFin
    exact Module.Finite.equiv e.symm⟩

end
end BiranII.NativeOfficialOrdinaryMarkedWeightedSections
