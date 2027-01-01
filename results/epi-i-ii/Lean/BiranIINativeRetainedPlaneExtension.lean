import BiranIINativeRetainedBinaryProjectiveAutomorphism

/-! The actual original plane change extends the already verified retained
binary change, keeping the distinguished homogeneous parameter X_none.
No new choice of attaching labels is made. -/
namespace BiranII.NativeRetainedPlaneExtension
open AlgebraicGeometry CategoryTheory MvPolynomial
open BiranII.ActualTauFirstAttachingTopForm
open BiranII.NativeRetainedBinaryFormEquiv
open BiranII.NativeRetainedBinaryProjectiveAutomorphism
open BiranII.ProjectiveLabelledHyperplaneMap BiranII.PolynomialDeletePivot
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
noncomputable section
universe u
variable (k : Type u) [Field k]
local notation "P" => (MvPolynomial (Option (Fin 2)) k)
local notation "D" => (MvPolynomial RetainedLabels k)
local notation "G" => (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k)
local notation "H" => (MvPolynomial.homogeneousSubmodule RetainedLabels k)

def planeRetainedRename : D →ₐ[k] P :=
  MvPolynomial.rename Subtype.val

def planeLinearCoord (g : (k × k) →ₗ[k] (k × k)) : Option (Fin 2) → P
  | none => X none
  | some j => planeRetainedRename k (retainedLinearCoord k g (retainedAxis j))

def planeLinearSubstitution (g : (k × k) →ₗ[k] (k × k)) : P →ₐ[k] P :=
  MvPolynomial.aeval (planeLinearCoord k g)

theorem planeLinearSubstitution_X_none (g : (k × k) →ₗ[k] (k × k)) :
    planeLinearSubstitution k g (X none) = X none := by
  simp [planeLinearSubstitution,planeLinearCoord]

theorem planeLinearSubstitution_X_some (g : (k × k) →ₗ[k] (k × k)) (j : Fin 2) :
    planeLinearSubstitution k g (X (some j)) =
      planeRetainedRename k (retainedLinearSubstitution k g (X (retainedAxis j))) := by
  simp [planeLinearSubstitution,planeLinearCoord,retainedLinearSubstitution]

theorem actual_plane_linear_coord_degree (g : (k × k) →ₗ[k] (k × k))
    (j : Option (Fin 2)) : planeLinearCoord k g j ∈ G 1 := by
  cases j with
  | none => exact X_mem_homogeneousSubmodule none
  | some j =>
    exact (mem_homogeneousSubmodule _ _).mpr
      (IsHomogeneous.rename_isHomogeneous
        ((mem_homogeneousSubmodule _ _).mp
          (actual_retained_linear_coord_degree k g (retainedAxis j))))

def planeLinearSubstitutionGraded (g : (k × k) →ₗ[k] (k × k)) : G →+*ᵍ G where
  toRingHom := (planeLinearSubstitution k g).toRingHom
  map_mem := by
    intro n p hp
    have hh : p.IsWeightedHomogeneous (fun _ : Option (Fin 2) => (1 : ℕ)) n := by
      simpa only [nsmul_eq_mul,mul_one,Nat.cast_id] using
        ((mem_homogeneousSubmodule _ _).mp hp).isWeightedHomogeneous_const (1 : ℕ)
    exact hh.aeval_mem (actual_plane_linear_coord_degree k g)

theorem actual_plane_substitution_rename (g : (k × k) →ₗ[k] (k × k)) (p : D) :
    planeLinearSubstitution k g (planeRetainedRename k p) =
      planeRetainedRename k (retainedLinearSubstitution k g p) := by
  have hh : (planeLinearSubstitution k g).comp (planeRetainedRename k) =
      (planeRetainedRename k).comp (retainedLinearSubstitution k g) := by
    apply MvPolynomial.algHom_ext
    rintro ⟨j,hj⟩
    cases j with
    | none => exact (hj rfl).elim
    | some j =>
      change planeLinearSubstitution k g (MvPolynomial.rename Subtype.val (X (retainedAxis j))) =
        planeRetainedRename k (retainedLinearSubstitution k g (X (retainedAxis j)))
      rw [MvPolynomial.rename_X]
      exact planeLinearSubstitution_X_some k g j
  exact DFunLike.congr_fun hh p

theorem actual_plane_retained_delete_rename (p : D) :
    polynomialDeletePivot (k := k) (none : Option (Fin 2)) (planeRetainedRename k p) = p := by
  have hh : (polynomialDeletePivot (k := k) (none : Option (Fin 2))).comp
      (planeRetainedRename k) = AlgHom.id k D := by
    apply MvPolynomial.algHom_ext
    intro a
    change polynomialDeletePivot (k := k) (none : Option (Fin 2))
      (MvPolynomial.rename Subtype.val (X a)) = X a
    rw [MvPolynomial.rename_X,polynomialDeletePivot_X]
  exact DFunLike.congr_fun hh p

theorem actual_plane_linear_substitution_leftInverse [Infinite k]
    (g : (k × k) ≃ₗ[k] (k × k)) :
    Function.LeftInverse (planeLinearSubstitutionGraded k g.symm.toLinearMap)
      (planeLinearSubstitutionGraded k g.toLinearMap) := by
  have hh : (planeLinearSubstitution k g.symm.toLinearMap).comp
      (planeLinearSubstitution k g.toLinearMap) = AlgHom.id k P := by
    apply MvPolynomial.algHom_ext
    intro j
    change planeLinearSubstitution k g.symm.toLinearMap
      (planeLinearSubstitution k g.toLinearMap (X j)) = X j
    cases j with
    | none => rw [planeLinearSubstitution_X_none,planeLinearSubstitution_X_none]
    | some j =>
      have hInv := actual_retained_linear_substitution_leftInverse k g (X (retainedAxis j))
      change retainedLinearSubstitution k g.symm.toLinearMap
        (retainedLinearSubstitution k g.toLinearMap (X (retainedAxis j))) =
          X (retainedAxis j) at hInv
      rw [planeLinearSubstitution_X_some,actual_plane_substitution_rename,hInv]
      exact MvPolynomial.rename_X _ _
  intro p
  exact DFunLike.congr_fun hh p

theorem actual_plane_substitution_delete (g : (k × k) →ₗ[k] (k × k)) :
    (projectiveLabelledHyperplaneGraded (k := k) (none : Option (Fin 2))).comp
      (planeLinearSubstitutionGraded k g) =
      (retainedLinearSubstitutionGraded k g).comp
        (projectiveLabelledHyperplaneGraded (k := k) (none : Option (Fin 2))) := by
  have hh : (polynomialDeletePivot (k := k) (none : Option (Fin 2))).comp
      (planeLinearSubstitution k g) =
      (retainedLinearSubstitution k g).comp
        (polynomialDeletePivot (k := k) (none : Option (Fin 2))) := by
    apply MvPolynomial.algHom_ext
    intro j
    change polynomialDeletePivot (k := k) (none : Option (Fin 2))
      (planeLinearSubstitution k g (X j)) =
      retainedLinearSubstitution k g (polynomialDeletePivot (k := k) none (X j))
    cases j with
    | none =>
      rw [planeLinearSubstitution_X_none]
      have h : polynomialDeletePivot (k := k) (none : Option (Fin 2)) (X none) = 0 := by
        simp [polynomialDeletePivot]
      rw [h,map_zero]
    | some j =>
      rw [planeLinearSubstitution_X_some,actual_plane_retained_delete_rename]
      have h : polynomialDeletePivot (k := k) (none : Option (Fin 2)) (X (some j)) =
          X (retainedAxis j) := polynomialDeletePivot_X none (retainedAxis j)
      rw [h]
  apply GradedRingHom.ext
  intro z
  change polynomialDeletePivot (k := k) (none : Option (Fin 2))
      (planeLinearSubstitution k g z) =
    retainedLinearSubstitution k g (polynomialDeletePivot (k := k) none z)
  exact congrArg (fun h : P →ₐ[k] D => h z) hh

def actualRetainedPlaneIso [Infinite k] (g : (k × k) ≃ₗ[k] (k × k)) :
    Proj G ≅ Proj G :=
  Proj.mapIso (planeLinearSubstitutionGraded k g.toLinearMap)
    (planeLinearSubstitutionGraded k g.symm.toLinearMap)
    (actual_plane_linear_substitution_leftInverse k g.symm)
    (actual_plane_linear_substitution_leftInverse k g)

theorem actual_retained_plane_iso_ground [Infinite k] (g : (k × k) ≃ₗ[k] (k × k)) :
    (actualRetainedPlaneIso k g).hom ≫ Proj.toSpecCoeff (R := k) G =
      Proj.toSpecCoeff (R := k) G := by
  rw [actualRetainedPlaneIso,Proj.mapIso_hom]
  apply Proj.map_toSpecCoeff
  intro c
  apply Subtype.ext
  change planeLinearSubstitution k g.toLinearMap (C c) = C c
  simp [planeLinearSubstitution]

theorem actual_retained_plane_iso_hyperplane [Infinite k]
    (g : (k × k) ≃ₗ[k] (k × k)) :
    projectiveLabelledHyperplane (k := k) (none : Option (Fin 2)) ≫
      (actualRetainedPlaneIso k g).hom =
      (actualRetainedProjectiveLinearIso k g).hom ≫
        projectiveLabelledHyperplane (k := k) (none : Option (Fin 2)) := by
  let f := planeLinearSubstitutionGraded k g.toLinearMap
  let e := retainedLinearSubstitutionGraded k g.toLinearMap
  let b := projectiveLabelledHyperplaneGraded (k := k) (none : Option (Fin 2))
  have hf : HomogeneousIdeal.irrelevant G ≤ (HomogeneousIdeal.irrelevant G).map f :=
    HomogeneousIdeal.irrelevant_le_map_of_surjective f
      (actual_plane_linear_substitution_leftInverse k g.symm).surjective
  have he : HomogeneousIdeal.irrelevant H ≤ (HomogeneousIdeal.irrelevant H).map e :=
    HomogeneousIdeal.irrelevant_le_map_of_surjective e
      (actual_retained_linear_substitution_leftInverse k g.symm).surjective
  have hb : HomogeneousIdeal.irrelevant H ≤ (HomogeneousIdeal.irrelevant G).map b :=
    projective_labelled_hyperplane_irrelevant (k := k) none
  have h : b.comp f = e.comp b := actual_plane_substitution_delete k g.toLinearMap
  change Proj.map b hb ≫ Proj.map f hf = Proj.map e he ≫ Proj.map b hb
  rw [← Proj.map_comp f b hf hb,← Proj.map_comp b e hb he]
  exact Proj.map_congr h _ _

theorem actual_retained_plane_iso_affine_open [Infinite k]
    (g : (k × k) ≃ₗ[k] (k × k)) :
    (actualRetainedPlaneIso k g).hom ⁻¹ᵁ (Proj.basicOpen G (X none)) =
      Proj.basicOpen G (X none) := by
  rw [actualRetainedPlaneIso,Proj.mapIso_hom,Proj.map_preimage_basicOpen]
  exact congrArg (Proj.basicOpen G) (planeLinearSubstitution_X_none k g.toLinearMap)

end
end BiranII.NativeRetainedPlaneExtension
