import BiranIISecondCenterDisjointIdealBaseChange
import EPISchemeWeightedIdealSupport
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-! On the given affine containing one marked point, choose a
principal refinement avoiding every other member of the same
finite disjoint closed roster. Its centre ideal is exactly the
extension of the given mark's affine kernel. The localized
residue arrow is the original marked arrow, not a re-selection. -/
namespace BiranII.NativeClusterNearOwnPrincipalCentre
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Scheme.IdealSheafData
open BiranII.SecondCenterDisjointIdealBaseChange
open EPI.SchemeWeightedIdealSupport
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w

theorem actual_native_near_center_own_principal
    {k A : Type u} [Field k] [CommRing A]
    {Y : Scheme.{u}} {ν : Type w} [Fintype ν]
    (q : ν → (Spec (CommRingCat.of k) ⟶ Y))
    (hClosed : ∀ b, IsClosedImmersion (q b))
    (hDisj : Pairwise fun a b => Disjoint ((q a).ker.support : Set Y)
      ((q b).ker.support : Set Y))
    (a : ν) (v : Spec (CommRingCat.of A) ⟶ Y) [IsOpenImmersion v]
    (ρ : A →+* k) (hMark : Spec.map (CommRingCat.ofHom ρ) ≫ v = q a) :
    ∃ (d : A) (hd : ρ d ≠ 0),
      let B := Localization.Away d
      let c : A →+* B := algebraMap A B
      let j := Spec.map (CommRingCat.ofHom c)
      let v' := j ≫ v
      let ρ' : B →+* k := IsLocalization.Away.lift (S := B) (g := ρ) d
        (isUnit_iff_ne_zero.mpr hd)
      IsOpenImmersion v' ∧
      Spec.map (CommRingCat.ofHom ρ') ≫ v' = q a ∧
      (∀ b : ν, b ≠ a → (q b).ker.comap v' = ⊤) ∧
      (⨅ b, (q b).ker).comap v' =
        ofIdealTop (((RingHom.ker ρ).map c).map (Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom) := by
  classical
  let _ : IsClosedImmersion (q a) := hClosed a
  let _ : QuasiCompact (q a) := by
    constructor
    intro V _ _
    exact (Set.toFinite ((q a) ⁻¹' V : Set (PrimeSpectrum k))).isCompact
  let n : ν → ℕ := fun b => if b = a then 0 else 1
  let O : Y.IdealSheafData := ⨅ b, (q b).ker ^ n b
  let W : Y.Opens := O.support.compl
  have hSupp : (O.support : Set Y) =
      {y | ∃ b, n b ≠ 0 ∧ y ∈ ((q b).ker.support : Set Y)} :=
    support_iInf_powers (fun b => (q b).ker) n
  let m := Spec.map (CommRingCat.ofHom ρ)
  let x : Spec (CommRingCat.of A) := m (⊥ : PrimeSpectrum k)
  have hxMark : v x = q a (⊥ : PrimeSpectrum k) :=
    (Scheme.Hom.comp_apply m v (⊥ : PrimeSpectrum k)).symm.trans
      (congrArg (fun f : Spec (CommRingCat.of k) ⟶ Y => f (⊥ : PrimeSpectrum k)) hMark)
  have hOwn : q a (⊥ : PrimeSpectrum k) ∈ ((q a).ker.support : Set Y) := by
    rw [Scheme.Hom.support_ker,(q a).isClosedEmbedding.isClosed_range.closure_eq]
    exact Set.mem_range_self _
  have hxW : x ∈ v ⁻¹ᵁ W := by
    change v x ∉ (O.support : Set Y)
    intro h
    have h' := (congrArg (fun S : Set Y => v x ∈ S) hSupp).mp h
    obtain ⟨b,hb,hx⟩ := h'
    have hba : b ≠ a := by
      intro he
      exact hb (by simp [n,he])
    exact Set.disjoint_left.mp (hDisj (Ne.symm hba)) hOwn
      ((congrArg (fun y : Y => y ∈ ((q b).ker.support : Set Y)) hxMark).mp hx)
  obtain ⟨_,⟨d,rfl⟩,hd,hDW⟩ :=
    (Opens.isBasis_iff_nbhd.mp (PrimeSpectrum.isBasis_basic_opens (R := A))) hxW
  have hxd : PrimeSpectrum.comap ρ (⊥ : PrimeSpectrum k) ∈ PrimeSpectrum.basicOpen d := by
    change PrimeSpectrum.comap ρ (⊥ : PrimeSpectrum k) ∈ PrimeSpectrum.basicOpen d at hd
    exact hd
  have hqd : ρ d ≠ 0 := by
    have hn := (PrimeSpectrum.mem_basicOpen d (PrimeSpectrum.comap ρ (⊥ : PrimeSpectrum k))).mp hxd
    change ρ d ∉ (⊥ : Ideal k) at hn
    exact fun h => hn (Ideal.mem_bot.mpr h)
  let B := Localization.Away d
  let c : A →+* B := algebraMap A B
  let j := Spec.map (CommRingCat.ofHom c)
  let v' := j ≫ v
  let _ : IsOpenImmersion j := Scheme.isOpenImmersion_SpecMap_localizationAway
    (R := CommRingCat.of A) d
  have hOpen : IsOpenImmersion v' := inferInstanceAs (IsOpenImmersion (j ≫ v))
  have hj : j.opensRange = PrimeSpectrum.basicOpen d :=
    Scheme.Hom.opensRange_localizationAway (R := CommRingCat.of A) d
  have hW' (z : Spec (CommRingCat.of B)) : v' z ∈ W := by
    have hz : j z ∈ j.opensRange := Scheme.Hom.mem_opensRange.mpr ⟨z,rfl⟩
    rw [hj] at hz
    change v (j z) ∈ W
    exact hDW hz
  have hTop (b : ν) (hba : b ≠ a) : (q b).ker.comap v' = ⊤ := by
    apply (comap_eq_top_iff _ _).mpr
    apply top_unique
    intro z _
    change v' z ∉ ((q b).ker.support : Set Y)
    intro h
    have hw := hW' z
    change v' z ∉ (O.support : Set Y) at hw
    apply hw
    rw [hSupp]
    exact ⟨b, by simp [n,hba], h⟩
  have hI : (⨅ b, (q b).ker).comap v' = (q a).ker.comap v' := by
    calc
      _ = ⨅ b, (q b).ker.comap v' :=
        disjoint_supported_ideal_iInf_comap (fun b => (q b).ker) v' hDisj
      _ = _ := by
        apply le_antisymm (iInf_le _ a)
        apply le_iInf
        intro b
        by_cases h : b = a
        · subst b
          exact le_rfl
        · rw [hTop b h]
          exact le_top
  let ρ' : B →+* k := IsLocalization.Away.lift d (isUnit_iff_ne_zero.mpr hqd)
  have hc : ρ'.comp c = ρ := by
    apply RingHom.ext
    intro y
    exact IsLocalization.Away.lift_eq d (isUnit_iff_ne_zero.mpr hqd) y
  have hFactor : Spec.map (CommRingCat.ofHom ρ') ≫ j = m := by
    change Spec.map (CommRingCat.ofHom ρ') ≫ Spec.map (CommRingCat.ofHom c) =
      Spec.map (CommRingCat.ofHom ρ)
    rw [← Spec.map_comp,← CommRingCat.ofHom_comp,hc]
  have hMark' : Spec.map (CommRingCat.ofHom ρ') ≫ v' = q a :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ v) hFactor).trans hMark)
  have H : IsPullback m (𝟙 (Spec (CommRingCat.of k))) v (q a) :=
    IsPullback.of_vert_isIso_mono ⟨hMark.trans (Category.id_comp _).symm⟩
  have hOwnIdeal : (q a).ker.comap v = ofIdealTop
      ((RingHom.ker ρ).map (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom) :=
    (ker_eq_comap_of_isPullback (q a) H).symm.trans
      (Scheme.Hom.ker_Spec_map (CommRingCat.ofHom ρ))
  have hCentre : (⨅ b, (q b).ker).comap v' =
      ofIdealTop (((RingHom.ker ρ).map c).map (Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom) :=
    hI.trans ((comap_comp (q a).ker j v).trans
      ((congrArg (fun L : (Spec (CommRingCat.of A)).IdealSheafData => L.comap j)
        hOwnIdeal).trans (comap_ofIdealTop_map_ΓSpecIso_inv (CommRingCat.ofHom c) (RingHom.ker ρ))))
  exact ⟨d,hqd,hOpen,hMark',hTop,hCentre⟩

end
end BiranII.NativeClusterNearOwnPrincipalCentre
