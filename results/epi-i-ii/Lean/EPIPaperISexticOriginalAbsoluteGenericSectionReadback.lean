import EPIPaperISexticOriginalAbsoluteNormalizationChart

/-! Actual generic section-arrow readback for the canonical lift into the
original source. The only ring used is the actual original function field. -/
noncomputable section

namespace EPIPaperISexticProj
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K] (i : Fin 3)

abbrev literalOriginalAbsStdGenericOpen :=
  literalOriginalQGenericEmbedding K ⁻¹ᵁ literalOriginalAbsStdOpen K i

theorem literalOriginalAbsStdGenericLift_preimage [CharZero K] :
    literalOriginalGenericLiftToSource K ⁻¹ᵁ literalOriginalAbsStdSourceOpen K i =
      literalOriginalAbsStdGenericOpen K i := by
  let g := literalOriginalQGenericEmbedding K
  let v := literalOriginalGenericLiftToSource K
  let F := literalSexticOriginalToQuotient K
  let U := literalOriginalAbsStdOpen K i
  change v ⁻¹ᵁ F ⁻¹ᵁ U = g ⁻¹ᵁ U
  exact (Scheme.Hom.comp_preimage v F U).symm.trans
    (congrArg (fun a => a ⁻¹ᵁ U) (literalOriginalQGenericEmbedding_factors K).symm)

private theorem specMap_fromSpecStalk_appLE_exact {P : Scheme.{u}} (x : P)
    {L : CommRingCat.{u}} (u : P.presheaf.stalk x ⟶ L) (V : P.Opens) (hx : x ∈ V)
    (W : (Spec L).Opens) (hW : W ≤ (Spec.map u ≫ P.fromSpecStalk x) ⁻¹ᵁ V) :
    (Spec.map u ≫ P.fromSpecStalk x).appLE V W hW =
      P.presheaf.germ V x hx ≫ u ≫ (Scheme.ΓSpecIso L).inv ≫
        (Spec L).presheaf.map (homOfLE (le_top : W ≤ ⊤)).op := by
  let S := P.presheaf.stalk x
  let r : Spec L ⟶ Spec S := Spec.map u
  let v : Spec S ⟶ P := P.fromSpecStalk x
  let a := P.presheaf.germ V x hx
  let jS := (Scheme.ΓSpecIso S).inv
  let jL := (Scheme.ΓSpecIso L).inv
  let resS := (Spec S).presheaf.map (homOfLE (le_top : v ⁻¹ᵁ V ≤ ⊤)).op
  let resL := (Spec L).presheaf.map (homOfLE (le_top : W ≤ ⊤)).op
  let h : W ≤ r ⁻¹ᵁ (v ⁻¹ᵁ V) := hW
  have hv : v.app V = a ≫ jS ≫ resS := Scheme.fromSpecStalk_app hx
  have hmap : resS ≫ r.appLE (v ⁻¹ᵁ V) W h = r.appTop ≫ resL :=
    (Scheme.Hom.map_appLE r h (homOfLE (le_top : v ⁻¹ᵁ V ≤ ⊤)).op).trans rfl
  have hnat : u ≫ jL = jS ≫ r.appTop := Scheme.ΓSpecIso_inv_naturality u
  change (r ≫ v).appLE V W hW = a ≫ u ≫ jL ≫ resL
  calc
    (r ≫ v).appLE V W hW = v.app V ≫ r.appLE (v ⁻¹ᵁ V) W h :=
      Scheme.Hom.comp_appLE r v V W h
    _ = (a ≫ jS ≫ resS) ≫ r.appLE (v ⁻¹ᵁ V) W h :=
      congrArg (fun z => z ≫ r.appLE (v ⁻¹ᵁ V) W h) hv
    _ = a ≫ jS ≫ (resS ≫ r.appLE (v ⁻¹ᵁ V) W h) := by simp only [Category.assoc]
    _ = a ≫ jS ≫ (r.appTop ≫ resL) := congrArg (fun z => a ≫ jS ≫ z) hmap
    _ = a ≫ u ≫ jL ≫ resL := by
      exact (congrArg (fun z => a ≫ z) (Category.assoc jS r.appTop resL).symm).trans
        ((congrArg (fun z => a ≫ z ≫ resL) hnat.symm).trans
          (congrArg (fun z => a ≫ z) (Category.assoc u jL resL)))

theorem literalOriginalAbsStdGenericLift_appLE_germ [CharZero K] :
    (literalOriginalGenericLiftToSource K).appLE (literalOriginalAbsStdSourceOpen K i)
      (literalOriginalAbsStdGenericOpen K i)
      (literalOriginalAbsStdGenericLift_preimage K i).ge ≫
        (literalOriginalAbsStdGenericSectionsIso K i).hom =
      literalOriginalAbsStdBToField K i := by
  let P := Proj (grade K)
  let L := literalOriginalAbsField K
  let G := Spec L
  let η := genericPoint P
  let V := literalOriginalAbsStdSourceOpen K i
  let W := literalOriginalAbsStdGenericOpen K i
  let u : P.presheaf.stalk η ⟶ L := inv (literalOriginalGenericFieldArrow K)
  let a := P.germToFunctionField V
  let j := Scheme.ΓSpecIso L
  let hV : η ∈ V := literalOriginalAbsStdSourceOpen_hasGeneric K i
  let hW : W = ⊤ := literalOriginalQGenericEmbedding_preimage K
    (literalOriginalAbsStdOpen K i) (literalOriginalAbsStdOpen_hasGeneric K i)
  let e : Γ(G, W) ≅ Γ(G, ⊤) := G.presheaf.mapIso (eqToIso hW.symm).op
  have hres : G.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op = e.inv := by
    change G.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op =
      G.presheaf.map ((eqToIso hW.symm).inv).op
    exact congrArg (fun k : W ⟶ (⊤ : G.Opens) => G.presheaf.map k.op)
      (Subsingleton.elim _ _)
  have happ : (literalOriginalGenericLiftToSource K).appLE V W
      (literalOriginalAbsStdGenericLift_preimage K i).ge = a ≫ u ≫ j.inv ≫ e.inv := by
    have ho := specMap_fromSpecStalk_appLE_exact η u V hV W
      ((literalOriginalAbsStdGenericLift_preimage K i).ge)
    exact ho.trans (congrArg (fun r => a ≫ u ≫ j.inv ≫ r) hres)
  change ((literalOriginalGenericLiftToSource K).appLE V W
    (literalOriginalAbsStdGenericLift_preimage K i).ge) ≫ (e ≪≫ j).hom = a ≫ u
  rw [happ]
  simp [Category.assoc]

end EPIPaperISexticProj
