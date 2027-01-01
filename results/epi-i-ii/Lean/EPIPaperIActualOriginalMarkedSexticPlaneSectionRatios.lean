import EPIPaperIActualOriginalMarkedSexticToPlane
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic

/-! The actual native degree-six map of the original Marked.point e:
scheme-wide inverse images of the three labelled plane coordinate
opens, and structural section pullback sends each Y_j/Y_i to the
same literal degree-six form ratio V_j/V_i. This is needed for
genuine native line-bundle descent, not a pointwise approximation. -/
namespace EPI.Incidence.Coble.FirstNormalNativeLine
noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial HomogeneousLocalization TopologicalSpace
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble EPI.Incidence.Coble.ProjCoordinates
open TauCeti.MvPolynomial
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] (e : FieldOfDefinition →+* K)

abbrev markedTargetPlaneGrade := homogeneousSubmodule (Fin 3) K
abbrev MarkedTargetPlaneChart (i : Fin 3) := Away (markedTargetPlaneGrade K) (X i)
abbrev markedTargetPlaneInclusion (i : Fin 3) :=
  Proj.awayι (markedTargetPlaneGrade K) (X i) (ProjCoordinates.lin K i) Nat.zero_lt_one
abbrev markedTargetPlaneOpen (i : Fin 3) := Proj.basicOpen (markedTargetPlaneGrade K) (X i)
abbrev markedSexticSourceOpen (i : Fin 3) :=
  Proj.basicOpen (markedBinaryGrade K) (markedSexticForm K e i)
abbrev markedTargetPlaneRatio (i j : Fin 3) : MarkedTargetPlaneChart K i := awayXRatio i j
def markedTargetPlanePullback (i : Fin 3) :
    MarkedTargetPlaneChart K i →+* MarkedSexticFormChart K e i :=
  (markedSexticAffineCoordinates K e i).toRingHom.comp (ProjCoordinates.affineRead K i)
omit [CharZero K] in
theorem marked_target_plane_ratio_readback (i j : Fin 3) :
    markedTargetPlanePullback K e i (markedTargetPlaneRatio K i j) = markedSexticFormRatio K e i j := by
  change markedSexticAffineCoordinates K e i
    (ProjCoordinates.affineRead K i (awayXRatio i j)) = _
  rw [ProjCoordinates.read_ratio,marked_sextic_affine_coordinate_entry]
theorem marked_target_plane_away_chart (i : Fin 3) :
    markedSexticSourceChart K e i ≫ actualOriginalMarkedSexticToPlane K e =
    Spec.map (CommRingCat.ofHom (markedTargetPlanePullback K e i)) ≫ markedTargetPlaneInclusion K i := by
  rw [actual_original_marked_sextic_to_plane_chart]
  change Spec.map (CommRingCat.ofHom (markedSexticAffineCoordinates K e i).toRingHom) ≫
    (Spec.map (CommRingCat.ofHom (ProjCoordinates.affineRead K i)) ≫ markedTargetPlaneInclusion K i) = _
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (fun f => f ≫ markedTargetPlaneInclusion K i)
      (Spec.map_comp (CommRingCat.ofHom (ProjCoordinates.affineRead K i))
        (CommRingCat.ofHom (markedSexticAffineCoordinates K e i).toRingHom)).symm)

omit [CharZero K] in
private theorem sourceLocElem (i j : Fin 3) :
    (Away.isLocalizationElem (markedSexticForm_grade K e i) (markedSexticForm_grade K e j) :
      MarkedSexticFormChart K e i) = (markedSexticFormRatio K e i j)^6 := by
  apply HomogeneousLocalization.val_injective
  let f := markedSexticForm K e i
  let g := markedSexticForm K e j
  let s : Submonoid.powers f := ⟨f,⟨1,pow_one f⟩⟩
  let s₆ : Submonoid.powers f := ⟨f^6,⟨6,rfl⟩⟩
  have hs : s₆ = s^6 := by
    apply Subtype.ext
    exact (SubmonoidClass.coe_pow s 6).symm
  have h := congrArg (fun t : Submonoid.powers f => Localization.mk (g^6) t) hs
  simpa only [Away.isLocalizationElem, markedSexticFormRatio, HomogeneousLocalization.val_pow,
    Away.val_mk, Localization.mk_pow, pow_one,f,g,s,s₆] using h
omit [CharZero K] in
private theorem srcPreimage (i j : Fin 3) :
    (markedSexticSourceChart K e i) ⁻¹ᵁ markedSexticSourceOpen K e j =
      (PrimeSpectrum.basicOpen (markedSexticFormRatio K e i j) :
        (Spec (CommRingCat.of (MarkedSexticFormChart K e i))).Opens) := by
  have h := Proj.awayι_preimage_basicOpen (markedBinaryGrade K)
    (markedSexticForm_grade K e i) (by decide : 0 < 6)
    (markedSexticForm_grade K e j) (by decide : 0 < 6)
  rw [sourceLocElem K e i j,PrimeSpectrum.basicOpen_pow _ _ (by decide : 0 < (6 : ℕ))] at h
  exact h
omit [CharZero K] in
private theorem targetPreimage (i j : Fin 3) :
    (markedTargetPlaneInclusion K i) ⁻¹ᵁ markedTargetPlaneOpen K j =
      (PrimeSpectrum.basicOpen (markedTargetPlaneRatio K i j) :
        (Spec (CommRingCat.of (MarkedTargetPlaneChart K i))).Opens) := by
  have h := Proj.awayι_preimage_basicOpen (markedTargetPlaneGrade K)
    (ProjCoordinates.lin K i) Nat.zero_lt_one (ProjCoordinates.lin K j) Nat.zero_lt_one
  have hloc : (Away.isLocalizationElem (ProjCoordinates.lin K i) (ProjCoordinates.lin K j) :
      MarkedTargetPlaneChart K i) = markedTargetPlaneRatio K i j := by
    simp only [Away.isLocalizationElem, markedTargetPlaneRatio, awayXRatio_def, pow_one]
  rw [hloc] at h
  exact h
theorem actual_original_marked_sextic_to_plane_full_preimage (j : Fin 3) :
    (actualOriginalMarkedSexticToPlane K e) ⁻¹ᵁ markedTargetPlaneOpen K j =
      markedSexticSourceOpen K e j := by
  have hChart (i : Fin 3) :
      (markedSexticSourceChart K e i) ⁻¹ᵁ
        ((actualOriginalMarkedSexticToPlane K e) ⁻¹ᵁ markedTargetPlaneOpen K j) =
      (markedSexticSourceChart K e i) ⁻¹ᵁ markedSexticSourceOpen K e j := by
    rw [← Scheme.Hom.comp_preimage, marked_target_plane_away_chart K e i,
      Scheme.Hom.comp_preimage,targetPreimage K i j,SpecMap_preimage_basicOpen]
    change (PrimeSpectrum.basicOpen
      (markedTargetPlanePullback K e i (markedTargetPlaneRatio K i j)) :
        (Spec (CommRingCat.of (MarkedSexticFormChart K e i))).Opens) = _
    exact (congrArg (fun a : MarkedSexticFormChart K e i =>
      (PrimeSpectrum.basicOpen a : (Spec (CommRingCat.of (MarkedSexticFormChart K e i))).Opens))
      (marked_target_plane_ratio_readback K e i j)).trans (srcPreimage K e i j).symm
  ext x
  obtain ⟨i,z,rfl⟩ := (markedSexticActualCover K e).exists_eq x
  change Fin 3 at i
  let z' : Spec (CommRingCat.of (MarkedSexticFormChart K e i)) := z
  change markedSexticSourceChart K e i z' ∈
    ((actualOriginalMarkedSexticToPlane K e) ⁻¹ᵁ markedTargetPlaneOpen K j) ↔
      markedSexticSourceChart K e i z' ∈ markedSexticSourceOpen K e j
  have hz : z' ∈ (markedSexticSourceChart K e i) ⁻¹ᵁ
      ((actualOriginalMarkedSexticToPlane K e) ⁻¹ᵁ markedTargetPlaneOpen K j) ↔
      z' ∈ (markedSexticSourceChart K e i) ⁻¹ᵁ markedSexticSourceOpen K e j :=
    Iff.of_eq (congrArg (fun X : (Spec (CommRingCat.of (MarkedSexticFormChart K e i))).Opens => z' ∈ X)
      (hChart i))
  exact ((markedSexticSourceChart K e i).mem_preimage (x := z')
    (U := (actualOriginalMarkedSexticToPlane K e) ⁻¹ᵁ markedTargetPlaneOpen K j)).symm.trans
      (hz.trans ((markedSexticSourceChart K e i).mem_preimage (x := z')
        (U := markedSexticSourceOpen K e j)))

theorem marked_source_open_le_target_preimage (i : Fin 3) :
    markedSexticSourceOpen K e i ≤ (actualOriginalMarkedSexticToPlane K e) ⁻¹ᵁ markedTargetPlaneOpen K i :=
  (actual_original_marked_sextic_to_plane_full_preimage K e i).ge

theorem actual_original_marked_sextic_chart_sections (i : Fin 3) :
    Proj.awayToSection (markedTargetPlaneGrade K) (X i) ≫
      (actualOriginalMarkedSexticToPlane K e).appLE (markedTargetPlaneOpen K i)
        (markedSexticSourceOpen K e i) (marked_source_open_le_target_preimage K e i) =
      CommRingCat.ofHom (markedTargetPlanePullback K e i) ≫
        Proj.awayToSection (markedBinaryGrade K) (markedSexticForm K e i) := by
  let U := markedSexticSourceOpen K e i
  let W := markedTargetPlaneOpen K i
  let ν := actualOriginalMarkedSexticToPlane K e
  let h := marked_source_open_le_target_preimage K e i
  let F := ν.resLE W U h
  let P := CommRingCat.of (MarkedTargetPlaneChart K i)
  let S := CommRingCat.of (MarkedSexticFormChart K e i)
  let eW : W.toScheme ≅ Spec P :=
    Proj.basicOpenIsoSpec (markedTargetPlaneGrade K) (X i) (ProjCoordinates.lin K i) Nat.zero_lt_one
  let eU : U.toScheme ≅ Spec S :=
    Proj.basicOpenIsoSpec (markedBinaryGrade K) (markedSexticForm K e i)
      (markedSexticForm_grade K e i) (by decide : 0 < 6)
  let φ : P ⟶ S := CommRingCat.ofHom (markedTargetPlanePullback K e i)
  let g := Spec.map φ
  have hLine : F ≫ eW.hom = eU.hom ≫ g := by
    let k := markedTargetPlaneInclusion K i
    let _ : IsOpenImmersion k := inferInstanceAs (IsOpenImmersion
      (Proj.awayι (markedTargetPlaneGrade K) (X i) (ProjCoordinates.lin K i) Nat.zero_lt_one))
    apply (cancel_mono k).mp
    have hk : k = eW.inv ≫ W.ι := rfl
    have hS : eU.hom ≫ markedSexticSourceChart K e i = U.ι := by
      change eU.hom ≫ eU.inv ≫ U.ι = U.ι
      exact eU.hom_inv_id_assoc U.ι
    calc
      (F ≫ eW.hom) ≫ k = F ≫ W.ι := by rw [hk,Category.assoc,eW.hom_inv_id_assoc]
      _ = U.ι ≫ ν := ν.resLE_comp_ι h
      _ = eU.hom ≫ (markedSexticSourceChart K e i ≫ ν) :=
        ((Category.assoc eU.hom (markedSexticSourceChart K e i) ν).symm.trans
          (congrArg (fun f => f ≫ ν) hS)).symm
      _ = (eU.hom ≫ g) ≫ k :=
        (congrArg (fun f => eU.hom ≫ f) (marked_target_plane_away_chart K e i)).trans
          (Category.assoc eU.hom g k).symm
  let aW := Proj.awayToSection (markedTargetPlaneGrade K) (X i)
  let aU := Proj.awayToSection (markedBinaryGrade K) (markedSexticForm K e i)
  let ρ := ν.appLE W U h
  have hWA : eW.hom.appTop = (Scheme.ΓSpecIso P).hom ≫ aW ≫ W.topIso.inv :=
    Proj.basicOpenToSpec_app_top _ _
  have hUA : eU.hom.appTop = (Scheme.ΓSpecIso S).hom ≫ aU ≫ U.topIso.inv :=
    Proj.basicOpenToSpec_app_top _ _
  have hFA : F.appTop = W.topIso.hom ≫ ρ ≫ U.topIso.inv := ν.resLE_app_top h
  have hAPP : eW.hom.appTop ≫ F.appTop = g.appTop ≫ eU.hom.appTop :=
    (Scheme.Hom.comp_appTop F eW.hom).symm.trans
      ((congrArg (fun f : U.toScheme ⟶ Spec P => f.appTop) hLine).trans
        (Scheme.Hom.comp_appTop eU.hom g))
  change aW ≫ ρ = φ ≫ aU
  apply (cancel_mono U.topIso.inv).mp
  apply (cancel_epi (Scheme.ΓSpecIso P).hom).mp
  calc
    _ = eW.hom.appTop ≫ F.appTop := by
      rw [hWA,hFA]
      simp only [Category.assoc,Iso.inv_hom_id_assoc]
    _ = g.appTop ≫ eU.hom.appTop := hAPP
    _ = _ := by
      rw [hUA, ← Category.assoc g.appTop, Scheme.ΓSpecIso_naturality φ]
      simp only [Category.assoc]

theorem actual_original_marked_sextic_section_ratio (i j : Fin 3) :
    ((actualOriginalMarkedSexticToPlane K e).appLE (markedTargetPlaneOpen K i)
      (markedSexticSourceOpen K e i) (marked_source_open_le_target_preimage K e i)).hom
      ((Proj.awayToSection (markedTargetPlaneGrade K) (X i)).hom (markedTargetPlaneRatio K i j)) =
    (Proj.awayToSection (markedBinaryGrade K) (markedSexticForm K e i)).hom
      (markedSexticFormRatio K e i j) := by
  have h := congrArg
    (fun q : CommRingCat.of (MarkedTargetPlaneChart K i) ⟶
      Γ(Proj (markedBinaryGrade K),markedSexticSourceOpen K e i) =>
        q.hom (markedTargetPlaneRatio K i j)) (actual_original_marked_sextic_chart_sections K e i)
  exact h.trans (congrArg (Proj.awayToSection (markedBinaryGrade K) (markedSexticForm K e i)).hom
    (marked_target_plane_ratio_readback K e i j))

end
end EPI.Incidence.Coble.FirstNormalNativeLine
