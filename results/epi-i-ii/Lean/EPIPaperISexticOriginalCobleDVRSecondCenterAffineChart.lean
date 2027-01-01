import EPIPaperISexticOriginalCobleDVRSecondCenter

/-! The actual affine center of the second blow-up on U is a chart of the
same original strict Gamma, not an abstract quotient with a new embedding. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
variable (v : Fin 10 → K × K)

private def centerImageArrow :
    OriginalCobleActualStrictTransform K ⟶ (originalCobleDVRSecondCenter K v).subscheme :=
  (originalCobleDVRSecondCenterInclusion K v).toImage

private theorem centerImageArrow_over :
    centerImageArrow K v ≫ (originalCobleDVRSecondCenter K v).subschemeι =
      originalCobleDVRSecondCenterInclusion K v :=
  Scheme.Hom.toImage_imageι (originalCobleDVRSecondCenterInclusion K v)

private def centerImageIso :
    OriginalCobleActualStrictTransform K ≅ (originalCobleDVRSecondCenter K v).subscheme := by
  let j := originalCobleDVRSecondCenterInclusion K v
  let I := originalCobleDVRSecondCenter K v
  let i := I.subschemeι
  have hj : IsClosedImmersion j := originalCobleDVRSecondCenter_isClosedImmersion K v
  have hi : IsClosedImmersion i := inferInstanceAs (IsClosedImmersion I.subschemeι)
  have hker : j.ker = i.ker := (Scheme.IdealSheafData.ker_subschemeι I).symm
  have he : IsIso (centerImageArrow K v) :=
    @IsClosedImmersion.isIso_of_ker_eq _ _ _ j i hj hi (centerImageArrow K v)
      (centerImageArrow_over K v) hker
  exact @asIso _ _ _ _ (centerImageArrow K v) he

private theorem centerImageIso_hom_inclusion :
    (centerImageIso K v).hom ≫ (originalCobleDVRSecondCenter K v).subschemeι =
      originalCobleDVRSecondCenterInclusion K v := by
  have he : (centerImageIso K v).hom = centerImageArrow K v := rfl
  exact (congrArg (fun h => h ≫ (originalCobleDVRSecondCenter K v).subschemeι) he).trans
    (centerImageArrow_over K v)

abbrev OriginalCobleDVRSecondCentreAffineRing (U : (originalCobleDVRFirstGlued K v).affineOpens) :=
  Γ(originalCobleDVRFirstGlued K v, U.val) ⧸ (originalCobleDVRSecondCenter K v).ideal U

/-- Match the literal section-quotient scheme with its actual open
embedding in original Gamma. -/
def originalCobleDVRSecondCenterAffineChart
    (U : (originalCobleDVRFirstGlued K v).affineOpens) :
    Spec (CommRingCat.of (OriginalCobleDVRSecondCentreAffineRing K v U)) ⟶
      OriginalCobleActualStrictTransform K :=
  (originalCobleDVRSecondCenter K v).subschemeCover.f U ≫ (centerImageIso K v).inv

theorem originalCobleDVRSecondCenterAffineChart_isOpenImmersion
    (U : (originalCobleDVRFirstGlued K v).affineOpens) :
    IsOpenImmersion (originalCobleDVRSecondCenterAffineChart K v U) := by
  let I := originalCobleDVRSecondCenter K v
  let j := I.subschemeCover.f U
  let e := centerImageIso K v
  let _ : IsOpenImmersion j := I.subschemeCover.map_prop U
  let _ : IsOpenImmersion e.inv := inferInstance
  change IsOpenImmersion (j ≫ e.inv)
  exact IsOpenImmersion.comp j e.inv

theorem originalCobleDVRSecondCenterAffineChart_over_first
    (U : (originalCobleDVRFirstGlued K v).affineOpens) :
    originalCobleDVRSecondCenterAffineChart K v U ≫ originalCobleDVRSecondCenterInclusion K v =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk ((originalCobleDVRSecondCenter K v).ideal U))) ≫
        U.property.fromSpec := by
  let I := originalCobleDVRSecondCenter K v
  let j := I.subschemeCover.f U
  let i := originalCobleDVRSecondCenterInclusion K v
  let e := centerImageIso K v
  have he : e.inv ≫ i = I.subschemeι :=
    (congrArg (fun k => e.inv ≫ k) (centerImageIso_hom_inclusion K v).symm).trans
      (e.inv_hom_id_assoc I.subschemeι)
  change (j ≫ e.inv) ≫ i = _
  exact (Category.assoc j e.inv i).trans ((congrArg (fun k => j ≫ k) he).trans
    ((I.subschemeCover_map_subschemeι U).trans (I.glueDataObjι_ι U)))

theorem originalCobleDVRSecondCenterAffineChart_range
    (U : (originalCobleDVRFirstGlued K v).affineOpens) :
    Set.range (originalCobleDVRSecondCenterAffineChart K v U) =
      (originalCobleDVRSecondCenterInclusion K v ⁻¹ᵁ U.val : Set ↥(OriginalCobleActualStrictTransform K)) := by
  let I := originalCobleDVRSecondCenter K v
  let j := I.subschemeCover.f U
  let i := originalCobleDVRSecondCenterInclusion K v
  let e := centerImageIso K v
  let a := originalCobleDVRSecondCenterAffineChart K v U
  let _ : IsOpenImmersion a := originalCobleDVRSecondCenterAffineChart_isOpenImmersion K v U
  let _ : IsOpenImmersion j := I.subschemeCover.map_prop U
  let _ : IsOpenImmersion e.hom := inferInstance
  have hEq : a ≫ e.hom = j :=
    (Category.assoc j e.inv e.hom).trans ((congrArg (fun k => j ≫ k) e.inv_hom_id).trans (Category.comp_id j))
  have hRange : (a ≫ e.hom).opensRange = j.opensRange := by
    apply TopologicalSpace.Opens.ext
    exact congrArg (fun f : Spec (CommRingCat.of
      (OriginalCobleDVRSecondCentreAffineRing K v U)) ⟶ I.subscheme => Set.range f) hEq
  have hOp : (e.hom) ''ᵁ a.opensRange = i.imageι ⁻¹ᵁ U.val :=
    (Scheme.Hom.opensRange_comp a e.hom).symm.trans
      (hRange.trans (I.opensRange_subschemeCover_map U))
  have h : a.opensRange = i ⁻¹ᵁ U.val :=
    ((Scheme.Hom.preimage_image_eq e.hom a.opensRange).symm).trans
      ((congrArg (fun W : I.subscheme.Opens => e.hom ⁻¹ᵁ W) hOp).trans
        ((Scheme.Hom.comp_preimage e.hom i.imageι U.val).symm.trans
          (congrArg (fun f => f ⁻¹ᵁ U.val) (centerImageIso_hom_inclusion K v))))
  exact congrArg (fun W : (OriginalCobleActualStrictTransform K).Opens =>
    (W : Set ↥(OriginalCobleActualStrictTransform K))) h

theorem originalCobleDVRSecondCenterAffineChart_cartesian
    (U : (originalCobleDVRFirstGlued K v).affineOpens) :
    IsPullback
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk ((originalCobleDVRSecondCenter K v).ideal U))))
      (originalCobleDVRSecondCenterAffineChart K v U)
      U.property.fromSpec (originalCobleDVRSecondCenterInclusion K v) := by
  let _ : IsOpenImmersion (originalCobleDVRSecondCenterAffineChart K v U) :=
    originalCobleDVRSecondCenterAffineChart_isOpenImmersion K v U
  let _ : IsOpenImmersion U.property.fromSpec :=
    IsAffineOpen.isOpenImmersion_fromSpec U.property
  exact IsOpenImmersion.isPullback _ _ _ _
    (originalCobleDVRSecondCenterAffineChart_over_first K v U)
    ((congrArg (fun V : (originalCobleDVRFirstGlued K v).Opens =>
        originalCobleDVRSecondCenterInclusion K v ⁻¹ᵁ V) U.property.opensRange_fromSpec).trans
      (TopologicalSpace.Opens.ext (originalCobleDVRSecondCenterAffineChart_range K v U)).symm)

end EPIPaperISexticProj.E0AlgebraicSpecialization
