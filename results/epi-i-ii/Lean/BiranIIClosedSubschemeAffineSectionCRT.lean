import BiranIIClosedSubschemeAffineSectionEqualizer

/-! The actual finite pairwise disjoint closed union has independent
native sections on the same ambient affine open. The map is literally
the closed component restriction, via the certified CRT. -/
namespace BiranII.ClosedSubschemeAffineSectionCRT
open AlgebraicGeometry CategoryTheory Opposite
open BiranII.ClosedSubschemeAffineSectionEqualizer BiranII.ClosedSubschemeActualAffineRestrictionMap
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w

theorem actual_disjoint_closed_pieces_affine_sections
    {X : Scheme.{u}} {ι : Type w} [Finite ι] (J : ι → X.IdealSheafData)
    (h : Pairwise (fun i j => J i ⊔ J j = ⊤)) (U : X.affineOpens) :
    Function.Bijective (fun x : ClosedSections (⨅ i, J i) U =>
      fun i : ι => closedNativeRestriction (iInf_le J i) U x) := by
  let A : CommRingCat.{u} := Γ(X,U.val)
  let I := ⨅ i, J i
  let p : ι → Ideal A := fun i => (J i).ideal U
  let q : Ideal A := I.ideal U
  have hq : q = ⨅ i, p i := by
    change (⨅ i, J i).ideal U = ⨅ i, (J i).ideal U
    simp only [Scheme.IdealSheafData.ideal_iInf, iInf_apply]
  have hpr : Pairwise (fun i j => IsCoprime (p i) (p j)) := by
    intro i j hij
    apply Ideal.isCoprime_iff_sup_eq.mpr
    have hh : (J i ⊔ J j).ideal U = (⊤ : X.IdealSheafData).ideal U :=
      congrArg (fun K : X.IdealSheafData => K.ideal U) (h hij)
    exact hh
  let e₀ := I.subschemeObjIso U
  let e (i : ι) := (J i).subschemeObjIso U
  let eQ := Ideal.quotEquivOfEq hq
  let eCRT := Ideal.quotientInfRingEquivPiQuotient p hpr
  let r (i : ι) : ClosedSections I U ⟶ ClosedSections (J i) U :=
    closedNativeRestriction (iInf_le J i) U
  let ri (i : ι) : A ⧸ q →+* A ⧸ p i := Ideal.Quotient.factor ((iInf_le J i) U)
  have hR (i : ι) : e₀.inv ≫ r i ≫ (e i).hom = CommRingCat.ofHom (ri i) := by
    obtain ⟨_hp,hh⟩ := actual_closed_inclusion_appLE_is_quotient_factor I (J i) (iInf_le J i) U
    exact hh
  have hRead (z : ClosedSections I U) (i : ι) : (e i).hom (r i z) = ri i (e₀.hom z) := by
    have hInv : e₀.inv (e₀.hom z) = z := ConcreteCategory.congr_hom e₀.hom_inv_id z
    have hh := ConcreteCategory.congr_hom (hR i) (e₀.hom z)
    change (e i).hom (r i (e₀.inv (e₀.hom z))) = ri i (e₀.hom z) at hh
    exact (congrArg (fun x : ClosedSections I U => (e i).hom (r i x)) hInv.symm).trans hh
  have hCRT (y : A ⧸ q) (i : ι) : eCRT (eQ y) i = ri i y := by
    obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective y
    change Ideal.quotientInfRingEquivPiQuotient p hpr
      (Ideal.quotEquivOfEq hq (Ideal.Quotient.mk q z)) i =
        Ideal.Quotient.factor ((iInf_le J i) U) (Ideal.Quotient.mk q z)
    rw [Ideal.quotEquivOfEq_mk, Ideal.quotientInfRingEquivPiQuotient_mk_apply, Ideal.Quotient.factor_mk]
  let F : ClosedSections I U → ∀ i : ι, A ⧸ p i := fun z i => (e i).hom (r i z)
  have hF : F = fun z => eCRT (eQ (e₀.hom z)) :=
    funext (fun z => funext (fun i => (hRead z i).trans (hCRT (e₀.hom z) i).symm))
  have hf : Function.Bijective F := by
    rw [hF]
    exact eCRT.bijective.comp (eQ.bijective.comp (ConcreteCategory.bijective_of_isIso e₀.hom))
  change Function.Bijective (fun z => fun i => r i z)
  constructor
  · intro x y hxy
    apply hf.1
    exact funext (fun i => congrArg (fun z : ClosedSections (J i) U => (e i).hom z) (congrFun hxy i))
  · intro y
    obtain ⟨x,hx⟩ := hf.2 (fun i => (e i).hom (y i))
    exact ⟨x,funext (fun i => (ConcreteCategory.bijective_of_isIso (e i).hom).1 (congrFun hx i))⟩

end
end BiranII.ClosedSubschemeAffineSectionCRT
