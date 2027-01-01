import EPIPaperISexticOriginalCobleOldPuncturedPlaneSexticFrameOverlap

/-! For any actual old affine lying in the original puncture and one
plane coordinate chart, pull the literal F/Y_i^6 into its own old
sections. It is a regular generator of the actual Γ ideal on that
whole affine, not only on a differently chosen neighbourhood. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory HomogeneousLocalization
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

private abbrev Y := OriginalCobleGluedOldArm K
private abbrev π := originalCobleGluedOldProjection K
private abbrev j := originalCobleOldPuncturedLeg K
private abbrev k (i : Fin 3) := originalCoblePlaneChartSpecInclusion K i
private abbrev B (i : Fin 3) := Proj.basicOpen (planeGrade K) (planeY K i)
private abbrev f (i : Fin 3) :=
  Proj.awayToSection (planeGrade K) (planeY K i) (originalCoblePlaneChartSextic K i)

private theorem top_equiv_inv {S : Scheme.{u}} (U : S.Opens)
    (e : (⊤ : U.toScheme.Opens) ≤ U.ι ⁻¹ᵁ U) :
    U.topIso.inv = U.ι.appLE U ⊤ e := by
  rw [Scheme.Opens.ι_appLE]
  change S.presheaf.map (eqToHom U.ι_image_top).op = _
  exact congrArg S.presheaf.map (Subsingleton.elim _ _)

private theorem ideal_eq_open_map {S : Scheme.{u}} (I : S.IdealSheafData)
    (U V : S.affineOpens) (e : V.val=U.val) :
    (I.ideal U).map (S.presheaf.map (eqToHom e).op).hom = I.ideal V := by
  rcases U with ⟨U,hU⟩
  rcases V with ⟨V,hV⟩
  change V=U at e
  subst V
  have hId : S.presheaf.map ((eqToHom (show U=U from rfl)).op) =
      𝟙 (S.presheaf.obj (Opposite.op U)) := by
    rw [eqToHom_refl,CategoryTheory.op_id,S.presheaf.map_id]
  exact (congrArg (fun e => (I.ideal ⟨U,hU⟩).map e.hom) hId).trans
    (Ideal.map_id (I.ideal ⟨U,hV⟩))

theorem originalCobleOldStrictTransform_actual_punctured_affine_regular_plane_frame
    (i : Fin 3) (W : (Y K).affineOpens)
    (hx : Nonempty W.val)
    (hP : W.val ≤ originalCobleOldPuncturedOpen K)
    (hB : W.val ≤ (π K) ⁻¹ᵁ B K i) :
    let F := (π K).appLE (B K i) W.val hB (f K i)
    IsRegular F ∧ (originalCobleStrictTransformIdeal K).ideal W = Ideal.span (Set.singleton F) := by
  let T := W.val.toScheme
  let a : T ⟶ Y K := W.val.ι
  let Q := originalCobleOldPuncturedOpen K
  let _ : IsAffine T := W.property
  let _ : Nonempty T := hx
  let _ : IsOpenImmersion a := inferInstanceAs (IsOpenImmersion W.val.ι)
  let _ : IsOpenImmersion (j K) := inferInstanceAs (IsOpenImmersion Q.ι)
  have hr : Set.range a ⊆ Set.range (j K) := by
    intro y hy
    obtain ⟨x,rfl⟩ := hy
    exact ⟨⟨a x,hP x.property⟩,rfl⟩
  let c := IsOpenImmersion.lift (j K) a hr
  have hc : c ≫ j K = a := IsOpenImmersion.lift_fac (j K) a hr
  let _ : IsOpenImmersion (c ≫ j K) := (congrArg (fun z => IsOpenImmersion z) hc).mpr inferInstance
  let _ : IsOpenImmersion c := IsOpenImmersion.of_comp c (j K)
  let _ : IsOpenImmersion (j K ≫ π K) := originalCobleOldPuncturedLeg_comp_isOpenImmersion K
  let p := a ≫ π K
  have hp : c ≫ (j K ≫ π K) = p :=
    (Category.assoc _ _ _).symm.trans (congrArg (fun z => z ≫ π K) hc)
  let _ : IsOpenImmersion p := (congrArg (fun z => IsOpenImmersion z) hp).mp inferInstance
  let _ : IsOpenImmersion (k K i) := inferInstanceAs
    (IsOpenImmersion (Proj.awayι (planeGrade K) (planeY K i) (planeY_grade K i) Nat.zero_lt_one))
  have hRange : (k K i).opensRange = B K i :=
    Proj.opensRange_awayι (planeGrade K) (planeY K i) (planeY_grade K i) Nat.zero_lt_one
  have hr' : Set.range p ⊆ Set.range (k K i) := by
    intro y hy
    obtain ⟨x,rfl⟩ := hy
    have hx' : π K (a x) ∈ B K i := (Scheme.Hom.mem_preimage (π K)).mp (hB x.property)
    exact Scheme.Hom.mem_opensRange.mp ((congrArg (fun V => p x∈V) hRange).mpr
      ((congrArg (fun z => z∈B K i) (Scheme.Hom.comp_apply a (π K) x)).mpr hx'))
  let l := IsOpenImmersion.lift (k K i) p hr'
  have hl : l ≫ k K i = p := IsOpenImmersion.lift_fac (k K i) p hr'
  let _ : IsOpenImmersion (l ≫ k K i) := (congrArg (fun z => IsOpenImmersion z) hl).mpr inferInstance
  let _ : IsOpenImmersion l := IsOpenImmersion.of_comp l (k K i)
  obtain ⟨hreg,hIdeal⟩ :=
    originalCobleOldPuncturedPlaneSexticFrame_regular_and_ideal K i c l (hp.trans hl.symm)
  let J := originalCobleStrictTransformIdeal K
  let E := W.val.topIso.symm
  let e := E.commRingCatIsoToRingEquiv
  let F := (π K).appLE (B K i) W.val hB (f K i)
  let v₀ := originalCobleOldPuncturedPlaneSexticFrame K i l
  let hW : (⊤ : T.Opens) ≤ a ⁻¹ᵁ W.val := (W.val.ι_preimage_self).ge
  let hT : (⊤ : T.Opens) ≤ p ⁻¹ᵁ B K i := hW.trans (a.preimage_mono hB)
  have hC : (π K).appLE (B K i) W.val hB ≫ E.hom = p.appLE (B K i) ⊤ hT := by
    have he : E.hom = a.appLE W.val ⊤ hW := top_equiv_inv W.val hW
    exact (congrArg (fun w => (π K).appLE (B K i) W.val hB ≫ w) he).trans
      (Scheme.Hom.appLE_comp_appLE a (π K) _ _ _ hB hW)
  have hV : e F = v₀ := (ConcreteCategory.congr_hom hC (f K i)).trans
    (originalCobleOldPuncturedPlaneSexticFrame_plane_read K i l p hl.symm hT)
  have hIU : (J.comap a).ideal ⟨⊤,isAffineOpen_top T⟩ = Ideal.span (Set.singleton v₀) :=
    (congrArg (fun z => (J.comap z).ideal ⟨⊤,isAffineOpen_top T⟩) hc).symm.trans hIdeal
  have hIA : (J.comap a).ideal ⟨⊤,isAffineOpen_top T⟩ = (J.ideal W).map E.hom.hom := by
    let Z : (Y K).affineOpens := ⟨a ''ᵁ (⊤ : T.Opens), (isAffineOpen_top T).image_of_isOpenImmersion a⟩
    have h₀ : (J.comap a).ideal ⟨⊤,isAffineOpen_top T⟩ = J.ideal Z := by
      rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion, Scheme.Opens.ι_appIso]
      exact Ideal.comap_id (J.ideal Z)
    exact h₀.trans (ideal_eq_open_map J W Z W.val.ι_image_top).symm
  have hSpan : (Ideal.span (Set.singleton F)).map E.hom.hom = Ideal.span (Set.singleton v₀) :=
    (Ideal.map_span E.hom.hom (Set.singleton F)).trans
      ((congrArg Ideal.span Set.image_singleton).trans (congrArg (fun z => Ideal.span (Set.singleton z)) hV))
  have hJ : J.ideal W = Ideal.span (Set.singleton F) :=
    (Ideal.comap_map_of_bijective (I := J.ideal W) E.hom.hom e.bijective).symm.trans
      ((congrArg (Ideal.comap E.hom.hom) (hIA.symm.trans (hIU.trans hSpan.symm))).trans
        (Ideal.comap_map_of_bijective (I := Ideal.span (Set.singleton F)) E.hom.hom e.bijective))
  refine ⟨⟨?_,?_⟩,hJ⟩
  · intro x y h
    apply e.injective
    exact hreg.left ((congrArg₂ (· * ·) hV rfl).symm.trans
      ((map_mul e F x).symm.trans ((congrArg e h).trans
        ((map_mul e F y).trans (congrArg₂ (· * ·) hV rfl)))))
  · intro x y h
    apply e.injective
    exact hreg.right ((congrArg₂ (· * ·) rfl hV).symm.trans
      ((map_mul e x F).symm.trans ((congrArg e h).trans
        ((map_mul e y F).trans (congrArg₂ (· * ·) rfl hV)))))

end EPIPaperISexticProj.E0AlgebraicSpecialization
