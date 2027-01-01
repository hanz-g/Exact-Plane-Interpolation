import EPIPaperISexticOriginalCobleDVRSecondGenericProjectionLocalIso

/-! Glue the exact affine generic-open isomorphisms of the same
original second Rees into its genuine generic projection. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace BiranII
open scoped AlgebraicGeometry
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev F := originalCobleDVRFirstGlued K v
private abbrev X := OriginalCobleDVRSecondGlobalRees K v
private abbrev V := originalCobleDVRFirstGenericOpen K v
private abbrev π := originalCobleDVRSecondGlobalProjection K v
private abbrev I := {U : (F K v).affineOpens // U.val ≤ V K v}
private abbrev T (i : I K v) : (V K v).toScheme.Opens := (V K v).ι ⁻¹ᵁ i.val.val

private theorem actual_first_generic_affine_cover :
    (⨆ i : I K v, T K v i)=⊤ := by
  apply top_unique
  intro x _
  have hx : (V K v).ι x ∈ V K v := x.property
  obtain ⟨U,hUa,hxU,hUV⟩ := exists_isAffineOpen_mem_and_subset hx
  exact Opens.mem_iSup.mpr ⟨⟨⟨U,hUa⟩,hUV⟩,hxU⟩

private theorem actual_first_generic_affine_piece_image (i : I K v) :
    (V K v).ι ''ᵁ (T K v i) = i.val.val := by
  exact ((V K v).ι.image_preimage_eq_opensRange_inf i.val.val).trans
    ((congrArg (fun A : (F K v).Opens => A ⊓ i.val.val) (V K v).opensRange_ι).trans
      (inf_eq_right.mpr i.property))

theorem original_coble_actual_second_generic_restriction_isIso :
    IsIso (morphismRestrict (π K v) (V K v)) := by
  refine (IsZariskiLocalAtTarget.iff_of_iSup_eq_top
    (P := MorphismProperty.isomorphisms Scheme)
    (f := morphismRestrict (π K v) (V K v)) (T K v)
    (actual_first_generic_affine_cover K v)).mpr ?_
  intro i
  let e : Arrow.mk (morphismRestrict (morphismRestrict (π K v) (V K v)) (T K v i)) ≅
      Arrow.mk (morphismRestrict (π K v) i.val.val) :=
    morphismRestrictRestrict (π K v) (V K v) (T K v i) ≪≫
      morphismRestrictEq (π K v) (actual_first_generic_affine_piece_image K v i)
  exact ((MorphismProperty.isomorphisms Scheme).arrow_mk_iso_iff e).mpr
    (original_coble_actual_second_projection_iso_on_first_generic_affine K v i.val i.property)

def originalCobleDVRSecondActualGenericProjection :
    (originalCobleDVRSecondGenericOpen K v).toScheme ⟶ (V K v).toScheme :=
  ((X K v).isoOfEq (original_coble_actual_second_generic_open_is_first_preimage K v)).hom ≫
    morphismRestrict (π K v) (V K v)

theorem original_coble_actual_second_generic_projection_over_first :
    originalCobleDVRSecondActualGenericProjection K v ≫ (V K v).ι =
      (originalCobleDVRSecondGenericOpen K v).ι ≫ π K v := by
  unfold originalCobleDVRSecondActualGenericProjection
  rw [Category.assoc,morphismRestrict_ι,← Category.assoc,Scheme.isoOfEq_hom_ι]

theorem original_coble_actual_second_generic_projection_isIso :
    IsIso (originalCobleDVRSecondActualGenericProjection K v) := by
  let _ : IsIso (morphismRestrict (π K v) (V K v)) :=
    original_coble_actual_second_generic_restriction_isIso K v
  unfold originalCobleDVRSecondActualGenericProjection
  infer_instance

end EPIPaperISexticProj.E0AlgebraicSpecialization
