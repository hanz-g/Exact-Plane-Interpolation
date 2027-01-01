import BiranIIProjectiveLabelledHyperplaneMap

/-! The hyperplane's true standard affine maps on surviving labels.
The deleted ratio becomes zero; surviving ratios and k are fixed. -/
namespace BiranII.ProjectiveLabelledHyperplaneAway
open AlgebraicGeometry CategoryTheory MvPolynomial HomogeneousLocalization
open BiranII.ProjectiveLabelledHyperplaneMap BiranII.PolynomialDeletePivot
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u v

attribute [local instance] MvPolynomial.gradedAlgebra
variable {σ : Type v} {k : Type (max u v)} [CommRing k] (a : σ)
local notation "σa" => ({c : σ // c ≠ a})
local notation "P" => (MvPolynomial σ k)
local notation "D" => (MvPolynomial σa k)
local notation "G" => (MvPolynomial.homogeneousSubmodule σ k)
local notation "H" => (MvPolynomial.homogeneousSubmodule σa k)
local notation "F" => (projectiveLabelledHyperplaneGraded (k := k) a)

theorem mem_coord {s : Type v} (b : s) :
    (MvPolynomial.X b : MvPolynomial s k) ∈ MvPolynomial.homogeneousSubmodule s k 1 :=
  (mem_homogeneousSubmodule _ _).mpr (isHomogeneous_X k b)

def projectiveLabelledHyperplaneAway (b : σa) :
    Away G (MvPolynomial.X b.val) →+* Away H (MvPolynomial.X b) :=
  (Away.equivOfEq H (projective_labelled_hyperplane_X_forget (k := k) a b)).toRingHom.comp
    (Away.map F (MvPolynomial.X b.val))

theorem projective_labelled_hyperplane_away_ratio_keep (b c : σa) :
    projectiveLabelledHyperplaneAway (k := k) a b (TauCeti.MvPolynomial.awayXRatio (R := k) b.val c.val) =
      TauCeti.MvPolynomial.awayXRatio b c := by
  unfold projectiveLabelledHyperplaneAway
  simp only [RingHom.comp_apply, RingEquiv.coe_toRingHom, AlgEquiv.coe_toRingEquiv,
    TauCeti.MvPolynomial.awayXRatio_def, Away.map_mk, Away.equivOfEq_mk]
  simp only [projective_labelled_hyperplane_X_forget]

theorem projective_labelled_hyperplane_away_ratio_zero (b : σa) :
    projectiveLabelledHyperplaneAway (k := k) a b (TauCeti.MvPolynomial.awayXRatio (R := k) b.val a) = 0 := by
  unfold projectiveLabelledHyperplaneAway
  simp only [RingHom.comp_apply, RingEquiv.coe_toRingHom, AlgEquiv.coe_toRingEquiv,
    TauCeti.MvPolynomial.awayXRatio_def, Away.map_mk, Away.equivOfEq_mk]
  apply HomogeneousLocalization.val_injective
  simp only [Away.val_mk, HomogeneousLocalization.val_zero, projective_labelled_hyperplane_X_zero,
    Localization.mk_zero]

theorem projective_labelled_hyperplane_away_scalar (b : σa) (r : k) :
    projectiveLabelledHyperplaneAway (k := k) a b
      (algebraMap k (Away G (MvPolynomial.X b.val)) r) =
      algebraMap k (Away H (MvPolynomial.X b)) r := by
  have hs : F (algebraMap k P r) = algebraMap k D r :=
    (polynomialDeletePivot (k := k) a).commutes r
  rw [← Away.mk_zero_eq_algebraMap (𝒜 := G) (mem_coord (k := k) b.val) r]
  unfold projectiveLabelledHyperplaneAway
  simp only [RingHom.comp_apply, RingEquiv.coe_toRingHom, AlgEquiv.coe_toRingEquiv, Away.map_mk,
    Away.equivOfEq_mk]
  simp only [hs, Away.mk_zero_eq_algebraMap]

private theorem change_denominator_away_embedding
    {g h : D} (e : g = h) (hg : g ∈ H 1) (hh : h ∈ H 1) :
    Spec.map (CommRingCat.ofHom (Away.equivOfEq H e).toRingHom) ≫
      Proj.awayι H g hg Nat.one_pos = Proj.awayι H h hh Nat.one_pos := by
  subst h
  simp [Away.equivOfEq, Spec.map_id]

theorem projective_labelled_hyperplane_away_square (b : σa) :
    Proj.awayι H (MvPolynomial.X b) (mem_coord (k := k) b) Nat.one_pos ≫
      projectiveLabelledHyperplane (k := k) a =
      Spec.map (CommRingCat.ofHom (projectiveLabelledHyperplaneAway (k := k) a b)) ≫
        Proj.awayι G (MvPolynomial.X b.val) (mem_coord (k := k) b.val) Nat.one_pos := by
  have e := projective_labelled_hyperplane_X_forget (k := k) a b
  have he := change_denominator_away_embedding a e
    (GradedRingHom.map_mem F (mem_coord (k := k) b.val))
    (mem_coord (k := k) b)
  rw [← he, Category.assoc, projectiveLabelledHyperplane, Proj.awayι_comp_map,
    ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]
  rfl

end
end BiranII.ProjectiveLabelledHyperplaneAway
