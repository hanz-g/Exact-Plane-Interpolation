import BiranIINativeRetainedPlaneFirstReesRange

/-! Reindex precisely the actual FirstCenterTag preorder. The algebra of
the order iso is proved on variable schemes to prevent expanding a
concrete Proj in dependent proofs. The final specialization uses the exact
actual original/moved range and whole off-open image equations. -/
namespace BiranII.NativeRetainedPlaneFirstReesReindex
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.NativeRetainedPlaneExtension BiranII.NativeRetainedPlaneFirstReesCharts BiranII.OriginalSurfaceAffineZeroMark
open BiranII.OriginalFirstCenterAffineRange BiranII.OriginalAbsoluteFirstCenterCover
open BiranII.OriginalFirstCenterRelativeIndex
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
noncomputable section
universe u w
local notation "ProjF" F:arg => (Proj (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) F))
local notation "projF" F:arg =>
  (Proj.toSpecCoeff (R := F) (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) F))


private theorem first_tag_image_inverse_image {X Y : Scheme.{u}} (e : X ≅ Y) (U : X.Opens) :
    e.inv ''ᵁ (e.hom ''ᵁ U) = U := by
  rw [← Scheme.Hom.comp_image]
  apply TopologicalSpace.Opens.ext
  change Set.image (e.hom ≫ e.inv) (U : Set ↥X) = (U : Set ↥X)
  calc
    _ = Set.image (𝟙 X) (U : Set ↥X) :=
      congrArg (fun f : X ⟶ X => Set.image f (U : Set ↥X)) e.hom_inv_id
    _ = _ := by
      change Set.image id (U : Set ↥X) = (U : Set ↥X)
      exact Set.image_id _

private def firstTagImage {X Y : Scheme.{u}} {ι : Type w}
    (f : X ⟶ Y) [IsOpenImmersion f]
    (U : ι → X.Opens) (U' : ι → Y.Opens) (W : X.Opens) (W' : Y.Opens)
    (hW : f ''ᵁ W = W') (a : FirstCenterTag U W) : FirstCenterTag U' W' :=
  match a.tag with
  | Sum.inl i => FirstCenterTag.marked i
  | Sum.inr R => FirstCenterTag.off (f ''ᵁ R.val) ((f.image_mono R.property).trans_eq hW)

private theorem first_tag_inv_off_image {X Y : Scheme.{u}} (e : X ≅ Y)
    {W : X.Opens} {W' : Y.Opens} (hW : e.hom ''ᵁ W = W') : e.inv ''ᵁ W' = W :=
  (congrArg (fun V : Y.Opens => e.inv ''ᵁ V) hW.symm).trans
    (first_tag_image_inverse_image e W)

private def firstTagImageOrderIso {X Y : Scheme.{u}} {ι : Type w}
    (e : X ≅ Y) (U : ι → X.Opens) (U' : ι → Y.Opens) (W : X.Opens) (W' : Y.Opens)
    (hU : ∀ i, e.hom ''ᵁ U i = U' i) (hW : e.hom ''ᵁ W = W') :
    FirstCenterTag U W ≃o FirstCenterTag U' W' where
  toFun := firstTagImage e.hom U U' W W' hW
  invFun := firstTagImage e.inv U' U W' W (first_tag_inv_off_image e hW)
  left_inv := by
    rintro ⟨i | R⟩
    · rfl
    · exact congrArg (fun R' : {T : X.Opens // T ≤ W} => (⟨Sum.inr R'⟩ : FirstCenterTag U W))
        (Subtype.ext (first_tag_image_inverse_image e R.val))
  right_inv := by
    rintro ⟨i | R⟩
    · rfl
    · exact congrArg (fun R' : {T : Y.Opens // T ≤ W'} => (⟨Sum.inr R'⟩ : FirstCenterTag U' W'))
        (Subtype.ext (first_tag_image_inverse_image e.symm R.val))
  map_rel_iff' := by
    rintro ⟨i | R⟩ ⟨j | S⟩
    · rfl
    · rfl
    · change e.hom ''ᵁ R.val ≤ U' j ↔ R.val ≤ U j
      rw [← hU j]
      exact e.hom.image_le_image_iff R.val (U j)
    · change e.hom ''ᵁ R.val ≤ e.hom ''ᵁ S.val ↔ R.val ≤ S.val
      exact e.hom.image_le_image_iff R.val S.val

private theorem first_tag_image_order_iso_baseOpen
    {X Y : Scheme.{u}} {ι : Type w}
    (e : X ≅ Y) (U : ι → X.Opens) (U' : ι → Y.Opens) (W : X.Opens) (W' : Y.Opens)
    (hU : ∀ i, e.hom ''ᵁ U i = U' i) (hW : e.hom ''ᵁ W = W')
    (a : FirstCenterTag U W) :
    (firstTagImageOrderIso e U U' W W' hU hW a).baseOpen = e.hom ''ᵁ a.baseOpen := by
  rcases a with ⟨i | R⟩
  · exact (hU i).symm
  · rfl

abbrev actualPlaneFirstReesOldTag
    (F : Type u) [Field F] {ι : Type w}
    (A : ι → Type u) [∀ i, CommRing (A i)] [∀ i, Algebra F (A i)]
    (v : ∀ i, Spec (CommRingCat.of (A i)) ⟶ ProjF F) [∀ i, IsOpenImmersion (v i)]
    (hv : ∀ i, v i ≫ projF F = Spec.map (CommRingCat.ofHom (algebraMap F (A i))))
    (p : ι → F × F) : Type (max u w) :=
  FirstCenterTag (actualPlaneFirstReesOriginalAffineRange F A v hv)
    (originalAbsoluteFirstCenterOffSupport (π := projF F) (actualPlaneZeroCenter F p))

abbrev actualPlaneFirstReesNewTag
    (F : Type u) [Field F] [Infinite F] {ι : Type w}
    (A : ι → Type u) [∀ i, CommRing (A i)] [∀ i, Algebra F (A i)]
    (v : ∀ i, Spec (CommRingCat.of (A i)) ⟶ ProjF F) [∀ i, IsOpenImmersion (v i)]
    (hv : ∀ i, v i ≫ projF F = Spec.map (CommRingCat.ofHom (algebraMap F (A i))))
    (g : (F × F) ≃ₗ[F] (F × F)) (p : ι → F × F) : Type (max u w) :=
  FirstCenterTag (actualPlaneFirstReesMovedAffineRange F A v hv g)
    (originalAbsoluteFirstCenterOffSupport (π := projF F) (actualPlaneZeroCenter F (fun j => g (p j))))

def actualPlaneFirstReesTagOrderIso
    (F : Type u) [Field F] [Infinite F] {ι : Type w}
    (A : ι → Type u) [∀ i, CommRing (A i)] [∀ i, Algebra F (A i)]
    (v : ∀ i, Spec (CommRingCat.of (A i)) ⟶ ProjF F) [∀ i, IsOpenImmersion (v i)]
    (hv : ∀ i, v i ≫ projF F = Spec.map (CommRingCat.ofHom (algebraMap F (A i))))
    (g : (F × F) ≃ₗ[F] (F × F)) [Finite ι] (p : ι → F × F) :
    actualPlaneFirstReesOldTag F A v hv p ≃o actualPlaneFirstReesNewTag F A v hv g p :=
  firstTagImageOrderIso (actualRetainedPlaneParameterIso F g)
    (actualPlaneFirstReesOriginalAffineRange F A v hv)
    (actualPlaneFirstReesMovedAffineRange F A v hv g)
    (originalAbsoluteFirstCenterOffSupport (π := projF F) (actualPlaneZeroCenter F p))
    (originalAbsoluteFirstCenterOffSupport (π := projF F)
      (actualPlaneZeroCenter F (fun j => g (p j))))
    (actual_plane_first_rees_range_image F A v hv g)
    (actual_plane_first_rees_off_image F g p)

def actualPlaneFirstReesTagMove
    (F : Type u) [Field F] [Infinite F] {ι : Type w}
    (A : ι → Type u) [∀ i, CommRing (A i)] [∀ i, Algebra F (A i)]
    (v : ∀ i, Spec (CommRingCat.of (A i)) ⟶ ProjF F) [∀ i, IsOpenImmersion (v i)]
    (hv : ∀ i, v i ≫ projF F = Spec.map (CommRingCat.ofHom (algebraMap F (A i))))
    (g : (F × F) ≃ₗ[F] (F × F)) [Finite ι] (p : ι → F × F)
    (a : actualPlaneFirstReesOldTag F A v hv p) :
    actualPlaneFirstReesNewTag F A v hv g p :=
  actualPlaneFirstReesTagOrderIso F A v hv g p a

def actualPlaneFirstReesTagUnmove
    (F : Type u) [Field F] [Infinite F] {ι : Type w}
    (A : ι → Type u) [∀ i, CommRing (A i)] [∀ i, Algebra F (A i)]
    (v : ∀ i, Spec (CommRingCat.of (A i)) ⟶ ProjF F) [∀ i, IsOpenImmersion (v i)]
    (hv : ∀ i, v i ≫ projF F = Spec.map (CommRingCat.ofHom (algebraMap F (A i))))
    (g : (F × F) ≃ₗ[F] (F × F)) [Finite ι] (p : ι → F × F)
    (a : actualPlaneFirstReesNewTag F A v hv g p) :
    actualPlaneFirstReesOldTag F A v hv p :=
  (actualPlaneFirstReesTagOrderIso F A v hv g p).symm a

theorem actual_plane_first_rees_tag_base_image
    (F : Type u) [Field F] [Infinite F] {ι : Type w}
    (A : ι → Type u) [∀ i, CommRing (A i)] [∀ i, Algebra F (A i)]
    (v : ∀ i, Spec (CommRingCat.of (A i)) ⟶ ProjF F) [∀ i, IsOpenImmersion (v i)]
    (hv : ∀ i, v i ≫ projF F = Spec.map (CommRingCat.ofHom (algebraMap F (A i))))
    (g : (F × F) ≃ₗ[F] (F × F)) [Finite ι] (p : ι → F × F)
    (a : actualPlaneFirstReesOldTag F A v hv p) :
    (actualPlaneFirstReesTagOrderIso F A v hv g p a).baseOpen =
      (actualRetainedPlaneParameterIso F g).hom ''ᵁ a.baseOpen :=
  first_tag_image_order_iso_baseOpen (actualRetainedPlaneParameterIso F g)
    (actualPlaneFirstReesOriginalAffineRange F A v hv)
    (actualPlaneFirstReesMovedAffineRange F A v hv g)
    (originalAbsoluteFirstCenterOffSupport (π := projF F) (actualPlaneZeroCenter F p))
    (originalAbsoluteFirstCenterOffSupport (π := projF F)
      (actualPlaneZeroCenter F (fun j => g (p j))))
    (actual_plane_first_rees_range_image F A v hv g)
    (actual_plane_first_rees_off_image F g p) a

theorem actual_plane_first_rees_marked_tag_preserved
    (F : Type u) [Field F] [Infinite F] {ι : Type w}
    (A : ι → Type u) [∀ i, CommRing (A i)] [∀ i, Algebra F (A i)]
    (v : ∀ i, Spec (CommRingCat.of (A i)) ⟶ ProjF F) [∀ i, IsOpenImmersion (v i)]
    (hv : ∀ i, v i ≫ projF F = Spec.map (CommRingCat.ofHom (algebraMap F (A i))))
    (g : (F × F) ≃ₗ[F] (F × F)) [Finite ι] (p : ι → F × F)
    (i : ι) :
    actualPlaneFirstReesTagOrderIso F A v hv g p (FirstCenterTag.marked i) =
      FirstCenterTag.marked
        (U := actualPlaneFirstReesMovedAffineRange F A v hv g)
        (W := originalAbsoluteFirstCenterOffSupport (π := projF F)
          (actualPlaneZeroCenter F (fun j => g (p j)))) i := rfl

end
end BiranII.NativeRetainedPlaneFirstReesReindex
