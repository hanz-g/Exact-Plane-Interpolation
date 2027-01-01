import BiranIIOriginalLabelledProjectiveSpace
import TauCeti.RingTheory.MvPolynomial.HomogeneousLocalization

/-! The canonical original plane uses Option(Fin 2) with the distinguished
parameter coordinate none. For comparison with the actual ordinary X0
dehomogenization, move that very coordinate to Fin3 0, and preserve the
two ordered spatial coordinates. No new choice of projective plane. -/
namespace BiranII.OriginalTauFirstPlaneLabels
open AlgebraicGeometry CategoryTheory HomogeneousLocalization
open BiranII.OriginalLabelledProjectiveSpace
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

def tauFirstPlaneLabelEquiv : Option (Fin 2) ≃ Fin 3 :=
  (finSuccEquiv 2).symm

theorem tau_first_plane_parameter : tauFirstPlaneLabelEquiv none = 0 :=
  finSuccEquiv_symm_none

theorem tau_first_plane_axis (j : Fin 2) :
    tauFirstPlaneLabelEquiv (some j) = j.succ :=
  finSuccEquiv_symm_some j

def tauFirstPlaneIso (k : Type u) [CommRing k] :
    Proj (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k) ≅
      Proj (MvPolynomial.homogeneousSubmodule (Fin 3) k) :=
  labelledProjectiveIso k tauFirstPlaneLabelEquiv

theorem tau_first_plane_iso_over_ground (k : Type u) [CommRing k] :
    (tauFirstPlaneIso k).hom ≫
      Proj.toSpecCoeff (R := k) (MvPolynomial.homogeneousSubmodule (Fin 3) k) =
      Proj.toSpecCoeff (R := k) (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k) :=
  labelled_projective_iso_over_ground k tauFirstPlaneLabelEquiv

variable (k : Type u) [CommRing k]
local notation "G" => (MvPolynomial.homogeneousSubmodule (Fin 3) k)
local notation "H" => (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k)

private theorem tau_rename_X0 :
    labelledProjectiveRename k tauFirstPlaneLabelEquiv.symm (MvPolynomial.X (0 : Fin 3)) =
      (MvPolynomial.X none : MvPolynomial (Option (Fin 2)) k) := by
  change MvPolynomial.rename tauFirstPlaneLabelEquiv.symm (MvPolynomial.X (0 : Fin 3)) = _
  rw [MvPolynomial.rename_X, ← tau_first_plane_parameter, Equiv.symm_apply_apply]

private theorem tau_rename_X_axis (j : Fin 2) :
    labelledProjectiveRename k tauFirstPlaneLabelEquiv.symm (MvPolynomial.X j.succ) =
      (MvPolynomial.X (some j) : MvPolynomial (Option (Fin 2)) k) := by
  change MvPolynomial.rename tauFirstPlaneLabelEquiv.symm (MvPolynomial.X j.succ) = _
  rw [MvPolynomial.rename_X, ← tau_first_plane_axis, Equiv.symm_apply_apply]

def tauFirstPlaneAwayCoeff :
    Away G (MvPolynomial.X (0 : Fin 3)) →+* Away H (MvPolynomial.X none) :=
  (Away.equivOfEq H (tau_rename_X0 k)).toRingHom.comp
    (Away.map (labelledProjectiveRename k tauFirstPlaneLabelEquiv.symm) (MvPolynomial.X (0 : Fin 3)))

theorem tau_first_plane_away_ratio (j : Fin 2) :
    tauFirstPlaneAwayCoeff k (TauCeti.MvPolynomial.awayXRatio (R := k) 0 j.succ) =
      TauCeti.MvPolynomial.awayXRatio (R := k) none (some j) := by
  unfold tauFirstPlaneAwayCoeff
  simp only [RingHom.comp_apply,RingEquiv.coe_toRingHom,AlgEquiv.coe_toRingEquiv,
    TauCeti.MvPolynomial.awayXRatio_def,Away.map_mk,Away.equivOfEq_mk]
  simp only [tau_rename_X_axis]

theorem tau_first_plane_away_scalar (r : k) :
    tauFirstPlaneAwayCoeff k (algebraMap k (Away G (MvPolynomial.X (0 : Fin 3))) r) =
      algebraMap k (Away H (MvPolynomial.X none)) r := by
  let hm : (MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) k) ∈ G 1 :=
    MvPolynomial.X_mem_homogeneousSubmodule 0
  rw [← Away.mk_zero_eq_algebraMap (𝒜 := G) hm r]
  unfold tauFirstPlaneAwayCoeff
  simp only [RingHom.comp_apply,RingEquiv.coe_toRingHom,AlgEquiv.coe_toRingEquiv,
    Away.map_mk,Away.equivOfEq_mk]
  have hScalar : labelledProjectiveRename k tauFirstPlaneLabelEquiv.symm
      (algebraMap k (MvPolynomial (Fin 3) k) r) =
      algebraMap k (MvPolynomial (Option (Fin 2)) k) r :=
    (MvPolynomial.rename tauFirstPlaneLabelEquiv.symm).commutes r
  simp only [hScalar,Away.mk_zero_eq_algebraMap]

private theorem transport_away {f t : MvPolynomial (Option (Fin 2)) k} (he : f = t)
    (hf : f ∈ H 1) (ht : t ∈ H 1) :
    Spec.map (CommRingCat.ofHom (Away.equivOfEq (R := k) H he).toRingHom) ≫
      Proj.awayι H f hf Nat.one_pos = Proj.awayι H t ht Nat.one_pos := by
  subst t
  have hid : CommRingCat.ofHom (Away.equivOfEq (R := k) H (rfl : f = f)).toRingHom =
      𝟙 (CommRingCat.of (Away H f)) := rfl
  rw [hid,Spec.map_id,Category.id_comp]

theorem tau_first_plane_away_square :
    Proj.awayι H (MvPolynomial.X none) (MvPolynomial.X_mem_homogeneousSubmodule none) Nat.one_pos ≫
      (tauFirstPlaneIso k).hom =
      Spec.map (CommRingCat.ofHom (tauFirstPlaneAwayCoeff k)) ≫
        Proj.awayι G (MvPolynomial.X (0 : Fin 3))
          (MvPolynomial.X_mem_homogeneousSubmodule 0) Nat.one_pos := by
  let ρ := labelledProjectiveRename k tauFirstPlaneLabelEquiv.symm
  have hs : Function.Surjective ρ := (MvPolynomial.renameEquiv k tauFirstPlaneLabelEquiv.symm).surjective
  let hp : HomogeneousIdeal.irrelevant H ≤ (HomogeneousIdeal.irrelevant G).map ρ :=
    HomogeneousIdeal.irrelevant_le_map_of_surjective ρ hs
  have hMap : (tauFirstPlaneIso k).hom = Proj.map ρ hp :=
    labelled_projective_iso_hom k tauFirstPlaneLabelEquiv hp
  let hm : (MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) k) ∈ G 1 :=
    MvPolynomial.X_mem_homogeneousSubmodule 0
  have he := transport_away k (tau_rename_X0 k) (GradedRingHom.map_mem ρ hm)
    (MvPolynomial.X_mem_homogeneousSubmodule (none : Option (Fin 2)))
  rw [← he,Category.assoc,hMap,Proj.awayι_comp_map,← Spec.map_comp_assoc,← CommRingCat.ofHom_comp]
  rfl

end
end BiranII.OriginalTauFirstPlaneLabels
