import TauCeti.AlgebraicGeometry.Scheme.Opens
import EPIPaperISexticOriginalAbsoluteGenericSectionReadback

/-! The canonical comparison's actual section map on each of the three
original standard opens, identified by injectivity of the actual integral
closure inside the original function field. -/
noncomputable section

namespace EPIPaperISexticProj
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K] (i : Fin 3)

abbrev literalOriginalAbsStdNormalizedOpen :=
  literalOriginalAbsoluteNormalizationToQ K ⁻¹ᵁ literalOriginalAbsStdOpen K i

theorem literalOriginalAbsStdCanonical_preimage [CharZero K] :
    literalOriginalAbsoluteNormalizationToSource K ⁻¹ᵁ literalOriginalAbsStdSourceOpen K i =
      literalOriginalAbsStdNormalizedOpen K i := by
  let c := literalOriginalAbsoluteNormalizationToSource K
  let F := literalSexticOriginalToQuotient K
  let U := literalOriginalAbsStdOpen K i
  exact (Scheme.Hom.comp_preimage c F U).symm.trans
    (congrArg (fun a => a ⁻¹ᵁ U) (literalOriginalAbsoluteNormalizationToSource_over K))

theorem literalOriginalAbsStdToNormalization_preimage :
    (literalOriginalQGenericEmbedding K).toNormalization ⁻¹ᵁ
      literalOriginalAbsStdNormalizedOpen K i = literalOriginalAbsStdGenericOpen K i := by
  let g := literalOriginalQGenericEmbedding K
  let U := literalOriginalAbsStdOpen K i
  exact (Scheme.Hom.comp_preimage g.toNormalization g.fromNormalization U).symm.trans
    (congrArg (fun a => a ⁻¹ᵁ U) g.toNormalization_fromNormalization)

def literalOriginalAbsStdCanonicalSections [CharZero K] :
    literalOriginalAbsStdB K i ⟶
      Γ(literalOriginalAbsoluteNormalization K, literalOriginalAbsStdNormalizedOpen K i) :=
  (literalOriginalAbsoluteNormalizationToSource K).appLE (literalOriginalAbsStdSourceOpen K i)
    (literalOriginalAbsStdNormalizedOpen K i) (literalOriginalAbsStdCanonical_preimage K i).ge

theorem literalOriginalAbsStdCanonicalSections_toGeneric [CharZero K] :
    literalOriginalAbsStdCanonicalSections K i ≫
      (literalOriginalQGenericEmbedding K).toNormalization.appLE
        (literalOriginalAbsStdNormalizedOpen K i) (literalOriginalAbsStdGenericOpen K i)
        (literalOriginalAbsStdToNormalization_preimage K i).ge =
      (literalOriginalGenericLiftToSource K).appLE (literalOriginalAbsStdSourceOpen K i)
        (literalOriginalAbsStdGenericOpen K i) (literalOriginalAbsStdGenericLift_preimage K i).ge := by
  let τ := (literalOriginalQGenericEmbedding K).toNormalization
  let c := literalOriginalAbsoluteNormalizationToSource K
  let W := literalOriginalAbsStdGenericOpen K i
  let T := literalOriginalAbsStdNormalizedOpen K i
  let V := literalOriginalAbsStdSourceOpen K i
  have h := Scheme.Hom.appLE_comp_appLE τ c V T W
    (literalOriginalAbsStdCanonical_preimage K i).ge
    (literalOriginalAbsStdToNormalization_preimage K i).ge
  exact h.trans (Scheme.Hom.congr_appLE _
        (literalOriginalAbsoluteNormalizationToSource_onGeneric K) V W _ (literalOriginalAbsStdGenericLift_preimage K i).ge)

private theorem commRingCat_cancel_injective' {A B C : CommRingCat.{u}}
    (f g : A ⟶ B) (j : B ⟶ C) (hj : Function.Injective j)
    (h : f ≫ j = g ≫ j) : f = g := by
  apply CommRingCat.hom_ext_iff.mpr
  apply RingHom.ext
  intro x
  exact hj (congrArg (fun k : A ⟶ C => k x) h)

theorem literalOriginalAbsStdCanonicalSections_eq_iso_inv [CharZero K] :
    literalOriginalAbsStdCanonicalSections K i =
      (literalOriginalAbsoluteNormalizationStdSectionsIso K i).inv := by
  let A := literalOriginalAbsStdA K i
  let B := literalOriginalAbsStdB K i
  let L := literalOriginalAbsField K
  let N := literalOriginalAbsoluteNormalization K
  let T := literalOriginalAbsStdNormalizedOpen K i
  let W := literalOriginalAbsStdGenericOpen K i
  let U := literalOriginalAbsStdOpen K i
  let Q := LiteralSexticQuotientProj K
  let g := literalOriginalQGenericEmbedding K
  let C : CommRingCat := Γ(Spec L, g ⁻¹ᵁ U)
  let D := Γ(N, T)
  let _ : Algebra A C := (g.app U).hom.toAlgebra
  let _ : Algebra A L := (Q.germToFunctionField U).hom.toAlgebra
  let _ : Algebra A B := (literalOriginalAbsStdMap K i).hom.toAlgebra
  let E := literalOriginalAbsoluteNormalizationStdSectionsIso K i
  let e : C ≅ L := literalOriginalAbsStdGenericSectionsIso K i
  let eA : C ≃ₐ[A] L := AlgEquiv.ofCommutes e.commRingCatIsoToRingEquiv <| by
    intro a
    exact congrArg (fun q : A ⟶ L => q a) (literalOriginalAbsStdGenericSectionsIso_germ K i)
  let IC := CommRingCat.of (integralClosure A C)
  let IL := CommRingCat.of (integralClosure A L)
  let e₀ : D ≅ IC := g.normalizationObjIso (literalOriginalAbsStdOpen_isAffine K i)
  let e₁ : IC ≅ IL := eA.mapIntegralClosure.toRingEquiv.toCommRingCatIso
  let β : B ≅ IL := (literalOriginalAbsStdIntegralClosureIso K i).toRingEquiv.toCommRingCatIso
  let jC : IC ⟶ C :=
    ConcreteCategory.ofHom (C := CommRingCat) (X := IC) (Y := C)
      (show IC →+* C from (Subalgebra.val (integralClosure A C)).toRingHom)
  let jL : IL ⟶ L := CommRingCat.ofHom (Subalgebra.val (integralClosure A L)).toRingHom
  let a : D ⟶ C := g.toNormalization.appLE T W (literalOriginalAbsStdToNormalization_preimage K i).ge
  let b : B ⟶ L := literalOriginalAbsStdBToField K i
  let c : B ⟶ D := literalOriginalAbsStdCanonicalSections K i
  have hE : E = e₀ ≪≫ e₁ ≪≫ β.symm := rfl
  have ha : e₀.hom ≫ jC = a :=
    g.normalizationObjIso_hom_val (U := U) (literalOriginalAbsStdOpen_isAffine K i)
  have hcast : e₁.hom ≫ jL = jC ≫ e.hom := by
    apply CommRingCat.hom_ext_iff.mpr
    apply RingHom.ext
    intro x
    change ((eA.mapIntegralClosure x : integralClosure A L) : L) = eA (x : C)
    exact AlgEquiv.coe_mapIntegralClosure eA x
  have hb : β.hom ≫ jL = b := by
    apply CommRingCat.hom_ext_iff.mpr
    apply RingHom.ext
    intro x
    exact literalOriginalAbsStdIntegralClosureIso_val K i x
  have hc : (c ≫ a) ≫ e.hom = b :=
    (congrArg (fun z => z ≫ e.hom) (literalOriginalAbsStdCanonicalSections_toGeneric K i)).trans
      (literalOriginalAbsStdGenericLift_appLE_germ K i)
  have hr : (c ≫ (e₀.hom ≫ e₁.hom)) ≫ jL = β.hom ≫ jL := by
    calc
      (c ≫ (e₀.hom ≫ e₁.hom)) ≫ jL = c ≫ e₀.hom ≫ (e₁.hom ≫ jL) := by
        simp only [Category.assoc]
      _ = (c ≫ (e₀.hom ≫ jC)) ≫ e.hom := by rw [hcast]; simp only [Category.assoc]
      _ = (c ≫ a) ≫ e.hom := congrArg (fun z => (c ≫ z) ≫ e.hom) ha
      _ = b := hc
      _ = β.hom ≫ jL := hb.symm
  have h : c ≫ (e₀.hom ≫ e₁.hom) = β.hom :=
    commRingCat_cancel_injective' _ _ jL Subtype.val_injective hr
  have he : c ≫ E.hom = 𝟙 B := by
    calc
      c ≫ E.hom = (c ≫ (e₀.hom ≫ e₁.hom)) ≫ β.inv := by
        rw [hE]
        simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
      _ = β.hom ≫ β.inv := congrArg (fun z => z ≫ β.inv) h
      _ = 𝟙 B := β.hom_inv_id
  change c = E.inv
  exact (cancel_mono E.hom).mp (he.trans E.inv_hom_id.symm)

end EPIPaperISexticProj
