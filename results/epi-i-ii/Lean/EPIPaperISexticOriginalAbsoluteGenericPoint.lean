import EPIPaperISexticOriginalGlobalGenericStalk
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.AlgebraicGeometry.Morphisms.Affine

/-! The original generic-field arrow and its actual lift into the original
source. The field is the genuine function field of the image quotient,
not a separately chosen RatFunc presentation. -/
noncomputable section

namespace EPIPaperISexticProj
open AlgebraicGeometry CategoryTheory TopologicalSpace
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K]

private abbrev OriginalAbsQ : Scheme.{u} := LiteralSexticQuotientProj K
private abbrev OriginalAbsP : Scheme.{u} := Proj (grade K)

def literalOriginalQGenericEmbedding :
    Spec (OriginalAbsQ K).functionField ⟶ OriginalAbsQ K :=
  (OriginalAbsQ K).fromSpecStalk (genericPoint (OriginalAbsQ K))

private theorem originalAbsQ_genericSpec_subsingleton :
    Subsingleton (Spec (OriginalAbsQ K).functionField) :=
  inferInstanceAs (Subsingleton (PrimeSpectrum (OriginalAbsQ K).functionField))

theorem literalOriginalQGenericEmbedding_apply (x : Spec (OriginalAbsQ K).functionField) :
    literalOriginalQGenericEmbedding K x = genericPoint (OriginalAbsQ K) := by
  let _ : Subsingleton (Spec (OriginalAbsQ K).functionField) :=
    originalAbsQ_genericSpec_subsingleton K
  have h₀ : literalOriginalQGenericEmbedding K
      (IsLocalRing.closedPoint (OriginalAbsQ K).functionField) =
      genericPoint (OriginalAbsQ K) :=
    Scheme.fromSpecStalk_closedPoint (x := genericPoint (OriginalAbsQ K))
  exact (congrArg (literalOriginalQGenericEmbedding K) (Subsingleton.elim x _)).trans h₀

instance literalOriginalQGenericEmbedding_isAffine :
    IsAffineHom (literalOriginalQGenericEmbedding K) := by
  let G := Spec (OriginalAbsQ K).functionField
  let g : G ⟶ OriginalAbsQ K := literalOriginalQGenericEmbedding K
  let _ : Subsingleton G := originalAbsQ_genericSpec_subsingleton K
  constructor
  intro U _
  let V : G.Opens := g ⁻¹ᵁ U
  change IsAffineOpen V
  by_cases h : (V : Set G).Nonempty
  · obtain ⟨x, hx⟩ := h
    have he : V = ⊤ := top_le_iff.mp fun y _ => (Subsingleton.elim x y) ▸ hx
    rw [he]
    exact isAffineOpen_top G
  · have he : V = ⊥ := le_bot_iff.mp fun y hy => (h ⟨y, hy⟩).elim
    have hb := (isAffineOpen_top G).basicOpen (0 : Γ(G, ⊤))
    rw [Scheme.basicOpen_zero] at hb
    rw [he]
    exact hb

theorem literalOriginalQGenericEmbedding_preimage
    (U : (OriginalAbsQ K).Opens) (hU : genericPoint (OriginalAbsQ K) ∈ U) :
    literalOriginalQGenericEmbedding K ⁻¹ᵁ U = ⊤ :=
  top_le_iff.mp fun x _ => by
    change literalOriginalQGenericEmbedding K x ∈ U
    rw [literalOriginalQGenericEmbedding_apply]
    exact hU

def literalOriginalGenericFieldArrow :
    (OriginalAbsQ K).functionField ⟶ (OriginalAbsP K).functionField :=
  eqToHom (congrArg (fun x : OriginalAbsQ K => (OriginalAbsQ K).presheaf.stalk x)
    (literalSexticOriginalToQuotient_mapsGeneric K).symm) ≫
      (literalSexticOriginalToQuotient K).stalkMap (genericPoint (OriginalAbsP K))

instance literalOriginalGenericFieldArrow_isIso [CharZero K] :
    IsIso (literalOriginalGenericFieldArrow K) := by
  let s := (literalSexticOriginalToQuotient K).stalkMap (genericPoint (OriginalAbsP K))
  let t : (OriginalAbsQ K).functionField ⟶
      (OriginalAbsQ K).presheaf.stalk
        (literalSexticOriginalToQuotient K (genericPoint (OriginalAbsP K))) :=
    eqToHom (congrArg (fun x : OriginalAbsQ K => (OriginalAbsQ K).presheaf.stalk x)
      (literalSexticOriginalToQuotient_mapsGeneric K).symm)
  have hs : IsIso s := literalSexticOriginalToQuotient_stalkMap_at_generic K
  have ht : IsIso t := by
    dsimp only [t]
    infer_instance
  change IsIso (t ≫ s)
  exact IsIso.comp_isIso' ht hs

private theorem specMap_eqToHom_fromSpecStalk {Y : Scheme.{u}} {x y : Y} (e : x = y) :
    Spec.map (eqToHom (congrArg (fun p : Y => Y.presheaf.stalk p) e)) ≫
      Y.fromSpecStalk x = Y.fromSpecStalk y := by
  subst y
  change Spec.map (𝟙 (Y.presheaf.stalk x)) ≫ Y.fromSpecStalk x = Y.fromSpecStalk x
  exact (congrArg (fun a => a ≫ Y.fromSpecStalk x) (Spec.map_id _)).trans (Category.id_comp _)

theorem literalOriginalGenericFieldArrow_square :
    Spec.map (literalOriginalGenericFieldArrow K) ≫ literalOriginalQGenericEmbedding K =
      (OriginalAbsP K).fromSpecStalk (genericPoint (OriginalAbsP K)) ≫
        literalSexticOriginalToQuotient K := by
  let P := OriginalAbsP K
  let Q := OriginalAbsQ K
  let F := literalSexticOriginalToQuotient K
  let η := genericPoint P
  let θ := genericPoint Q
  let h : θ = F η := (literalSexticOriginalToQuotient_mapsGeneric K).symm
  let t : Q.presheaf.stalk θ ⟶ Q.presheaf.stalk (F η) :=
    eqToHom (congrArg (fun x : Q => Q.presheaf.stalk x) h)
  let s := F.stalkMap η
  have ht : Spec.map t ≫ Q.fromSpecStalk θ = Q.fromSpecStalk (F η) :=
    specMap_eqToHom_fromSpecStalk h
  change Spec.map (t ≫ s) ≫ Q.fromSpecStalk θ = P.fromSpecStalk η ≫ F
  exact (congrArg (fun a => a ≫ Q.fromSpecStalk θ) (Spec.map_comp t s)).trans
    ((Category.assoc (Spec.map s) (Spec.map t) (Q.fromSpecStalk θ)).trans
      ((congrArg (fun a => Spec.map s ≫ a) ht).trans (Scheme.SpecMap_stalkMap_fromSpecStalk F)))

def literalOriginalGenericLiftToSource [CharZero K] :
    Spec (OriginalAbsQ K).functionField ⟶ OriginalAbsP K :=
  Spec.map (inv (literalOriginalGenericFieldArrow K)) ≫
    (OriginalAbsP K).fromSpecStalk (genericPoint (OriginalAbsP K))

theorem literalOriginalQGenericEmbedding_factors [CharZero K] :
    literalOriginalQGenericEmbedding K =
      literalOriginalGenericLiftToSource K ≫ literalSexticOriginalToQuotient K := by
  let k := literalOriginalGenericFieldArrow K
  let _ : IsIso k := literalOriginalGenericFieldArrow_isIso K
  let g := literalOriginalQGenericEmbedding K
  let v := (OriginalAbsP K).fromSpecStalk (genericPoint (OriginalAbsP K))
  let F := literalSexticOriginalToQuotient K
  have hk : Spec.map k ≫ g = v ≫ F := literalOriginalGenericFieldArrow_square K
  have ha : Spec.map (inv k) ≫ Spec.map k = 𝟙 _ := by
    rw [Spec.map_inv, IsIso.inv_hom_id]
  change g = (Spec.map (inv k) ≫ v) ≫ F
  exact (Category.id_comp g).symm.trans
    ((congrArg (fun a => a ≫ g) ha.symm).trans
      ((Category.assoc (Spec.map (inv k)) (Spec.map k) g).trans
        ((congrArg (fun a => Spec.map (inv k) ≫ a) hk).trans
          (Category.assoc (Spec.map (inv k)) v F).symm)))

end EPIPaperISexticProj
