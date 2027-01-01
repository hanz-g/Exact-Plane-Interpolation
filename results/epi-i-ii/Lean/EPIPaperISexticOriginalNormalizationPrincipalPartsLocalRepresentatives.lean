import EPIPaperISexticOriginalNormalizationPrincipalPartsGenericSupport

/-! Every section of the true principal-parts sheaf is represented near
each point of the original Q by a rational section. This uses the stalk of
the same sheaf cokernel, without claiming surjectivity on all sections. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite

namespace EPIPaperISexticProj
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K]

private abbrev Q := LiteralSexticQuotientProj K
private abbrev R := originalCurveRationalSheaf K
private abbrev P := originalNormalizationPrincipalPartsSheaf K
private abbrev f := originalNormalizationToCurveRationalSheaf K
private abbrev c : R K ⟶ P K := cokernel.π (f K)

set_option backward.isDefEq.respectTransparency false in
theorem originalNormalizationPrincipalParts_stalkProjection_surjective (y : Q K) :
    Function.Surjective ((originalPrincipalPartsStalkFunctor K y).map (c K)) := by
  let T := originalPrincipalPartsStalkFunctor K y
  have := Limits.preservesBinaryBiproducts_of_preservesBinaryCoproducts T
  let _ : T.Additive := CategoryTheory.Functor.additive_of_preservesBinaryBiproducts T
  let e := PreservesCokernel.iso T (f K)
  have h : T.map (c K) ≫ e.hom = cokernel.π (T.map (f K)) :=
    PreservesCokernel.π_iso_hom T (f K)
  let m : T.obj (R K) ⟶ cokernel (T.map (f K)) := cokernel.π (T.map (f K))
  have hm : Epi m := by
    dsimp only [m]
    infer_instance
  have hs : Function.Surjective m := (AddCommGrpCat.epi_iff_surjective m).mp hm
  intro z
  obtain ⟨w, hw⟩ := hs (e.hom z)
  have hw' : e.hom (T.map (c K) w) = cokernel.π (T.map (f K)) w :=
    DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom h) w
  exact ⟨w, (ConcreteCategory.bijective_of_isIso e.hom).1 (hw'.trans hw)⟩

set_option backward.isDefEq.respectTransparency false in
theorem originalNormalizationPrincipalParts_section_lifts_locally
    (U : (Q K).Opens) (y : Q K) (hyU : y ∈ U) (s : (P K).obj.obj (op U)) :
    ∃ (W : (Q K).Opens) (_ : y ∈ W) (i : W ⟶ U) (r : (R K).obj.obj (op W)),
      (c K).hom.app (op W) r = (P K).obj.map i.op s := by
  let T := originalPrincipalPartsStalkFunctor K y
  obtain ⟨r, hr⟩ := originalNormalizationPrincipalParts_stalkProjection_surjective K y
    (TopCat.Presheaf.germ (P K).obj U y hyU s)
  obtain ⟨V, hyV, t, ht⟩ := TopCat.Presheaf.exists_germ_eq (R K).obj (x := y) r
  have hg : TopCat.Presheaf.germ (P K).obj V y hyV ((c K).hom.app (op V) t) =
      TopCat.Presheaf.germ (P K).obj U y hyU s :=
    (TopCat.Presheaf.stalkFunctor_map_germ_apply V y hyV (c K).hom t).symm.trans
      ((congrArg (fun v => T.map (c K) v) ht).trans hr)
  obtain ⟨W, hyW, j, i, h⟩ := TopCat.Presheaf.germ_eq (P K).obj y hyV hyU _ _ hg
  have hNat : (c K).hom.app (op W) ((R K).obj.map j.op t) =
      (P K).obj.map j.op ((c K).hom.app (op V) t) :=
    DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom ((c K).hom.naturality j.op)) t
  exact ⟨W, hyW, i, (R K).obj.map j.op t, hNat.trans h⟩

end EPIPaperISexticProj
