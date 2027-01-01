import EPIPaperISexticOriginalNormalizationGammaFibreRegularity
import EPIPaperISexticOriginalNormalizationFiniteRationalRepresentatives
import EPIPaperISexticOriginalNormalizationRationalSectionRead

/-! Turn a fibrewise simultaneous approximation on the actual
normalization into a genuine global lift through the original cokernel. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite
open scoped AlgebraicGeometry

namespace EPIPaperISexticProj
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K]
private abbrev Q := LiteralSexticQuotientProj K
private abbrev N := literalOriginalAbsoluteNormalization K
private abbrev n := literalOriginalAbsoluteNormalizationToQ K
private abbrev c := literalOriginalAbsoluteNormalizationToSource K
private abbrev A := originalNormalizationAdditiveStructurePushforward K
private abbrev R := originalCurveRationalSheaf K
private abbrev Parts := originalNormalizationPrincipalPartsSheaf K
private abbrev f := originalNormalizationToCurveRationalSheaf K
private abbrev π : R K ⟶ Parts K := cokernel.π (f K)

set_option backward.isDefEq.respectTransparency false in
theorem originalNormalizationPrincipalParts_global_lift_of_fibre_approximation
    (s : (Parts K).obj.obj (op ⊤)) (r : (Q K).functionField)
    (hr : ∀ y : Q K, ∃ ρ : (Q K).functionField,
      OriginalNormalizationRationalRepresentative K s y ρ ∧
      ∀ x : N K, n K x = y →
        literalOriginalGenericFieldArrow K (r - ρ) ∈ originalBinaryProjRegularSubring K (c K x)) :
    ∃ b : (R K).obj.obj (op ⊤),
      (originalCurveRationalSectionRead K ⊤ (Set.mem_univ _)).hom b = r ∧
        (π K).hom.app (op ⊤) b = s := by
  let η := genericPoint (Q K)
  let hT : η ∈ (⊤ : (Q K).Opens) := Set.mem_univ η
  let topRead := originalCurveRationalSectionRead K ⊤ hT
  let b := topRead.inv r
  have htop : topRead.hom b = r :=
    DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom topRead.inv_hom_id) r
  refine ⟨b, htop, ?_⟩
  refine TopCat.Presheaf.section_ext (Parts K) ⊤ ((π K).hom.app (op ⊤) b) s ?_
  intro y hy
  obtain ⟨ρ, ⟨W, hyW, hηW, a, ha, haρ⟩, hρ⟩ := hr y
  obtain ⟨U, hyU, hηU, d, hd⟩ :=
    originalNormalization_gamma_hits_regular_on_fibre K y (r - ρ) hρ
  let V := U ⊓ W
  let hyV : y ∈ V := ⟨hyU, hyW⟩
  let hηV : η ∈ V := ⟨hηU, hηW⟩
  let i : V ⟶ W := homOfLE inf_le_right
  let j : W ⟶ (⊤ : (Q K).Opens) := homOfLE le_top
  let l : V ⟶ (⊤ : (Q K).Opens) := homOfLE le_top
  let vRead := originalCurveRationalSectionRead K V hηV
  let rV := (R K).obj.map l.op b
  let aV := (R K).obj.map i.op a
  let D : (A K).obj.obj (op V) :=
    (N K).presheaf.map (homOfLE ((n K).preimage_mono (show V ≤ U from inf_le_left))).op d
  have hrv : vRead.hom rV = r :=
    (DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom
      (originalCurveRationalSectionRead_restrict K l hT hηV)) b).trans htop
  have hav : vRead.hom aV = ρ :=
    (DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom
      (originalCurveRationalSectionRead_restrict K i hηW hηV)) a).trans haρ
  have hD : literalOriginalAbsNormalizationToFunctionField K V hηV D = r - ρ :=
    (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
      (literalOriginalAbsNormalizationToFunctionField_restrict K
        (show V ≤ U from inf_le_left) hηU hηV)) d).trans hd
  have hFD : vRead.hom ((f K).hom.app (op V) D) = r - ρ :=
    (DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom
      (originalNormalizationToCurveRationalSheaf_app K V hηV)) D).trans hD
  have hEq : rV - aV = (f K).hom.app (op V) D := by
    have hE : vRead.hom (rV - aV) = vRead.hom ((f K).hom.app (op V) D) :=
      (vRead.hom.hom.map_sub rV aV).trans ((congrArg₂ (· - ·) hrv hav).trans hFD.symm)
    have hInv (z : (R K).obj.obj (op V)) : vRead.inv (vRead.hom z) = z :=
      DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom vRead.hom_inv_id) z
    exact (hInv _).symm.trans ((congrArg (fun z => vRead.inv z) hE).trans (hInv _))
  let πV := (π K).hom.app (op V)
  have hC : (f K).hom.app (op V) ≫ πV = 0 :=
    congrArg (fun m : A K ⟶ Parts K => m.hom.app (op V)) (cokernel.condition (f K))
  have hz : πV ((f K).hom.app (op V) D) = 0 :=
    DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom hC) D
  have hL : πV rV = πV aV :=
    sub_eq_zero.mp ((πV.hom.map_sub rV aV).symm.trans
      ((congrArg (fun z => πV z) hEq).trans hz))
  have hn₁ : (Parts K).obj.map l.op ((π K).hom.app (op ⊤) b) = πV rV :=
    DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom ((π K).hom.naturality l.op).symm) b
  have hn₂ : πV aV = (Parts K).obj.map i.op ((π K).hom.app (op W) a) :=
    DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom ((π K).hom.naturality i.op)) a
  have hi : j.op ≫ i.op = l.op := Subsingleton.elim _ _
  have hcomp : (Parts K).obj.map j.op ≫ (Parts K).obj.map i.op = (Parts K).obj.map l.op :=
    (CategoryTheory.Functor.map_comp (Parts K).obj j.op i.op).symm.trans
      (congrArg (Parts K).obj.map hi)
  have hRest : (Parts K).obj.map l.op ((π K).hom.app (op ⊤) b) = (Parts K).obj.map l.op s :=
    hn₁.trans (hL.trans (hn₂.trans
      ((congrArg (fun z => (Parts K).obj.map i.op z) ha).trans
        (DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom hcomp) s))))
  refine (TopCat.Presheaf.germ_res_apply (Parts K).obj l y hyV _).symm.trans ?_
  exact (congrArg (fun z => TopCat.Presheaf.germ (Parts K).obj V y hyV z) hRest).trans
    (TopCat.Presheaf.germ_res_apply (Parts K).obj l y hyV s)

end EPIPaperISexticProj
