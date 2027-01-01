import EPIPaperICobleSecondNativeExceptionalPrincipalIntersectionSpec

/-! The Laurent overlap in the affine-line coordinate of one actual
exceptional chart. The ring equivalence localizes the *given actual
coordinate map*: the reduced native ratio is sent to X. The resulting
scheme iso commutes with the actual first intersection projection. -/
noncomputable section
namespace EPIPaperI.CobleSecondBlowupChart

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits BiranII
open scoped Polynomial
universe u
variable {A : Type u} [CommRing A] (I : Ideal A) (t s : actualReesIndex I)

theorem nativeExceptionalFibre_intersection_laurentChart
    (e : nativeExceptionalChartRing I t ≃+* (A ⧸ I)[X])
    (he : e (nativeExceptionalChartQuotient I t (reesChartRatio I t s)) = Polynomial.X) :
    ∃ k : Spec (CommRingCat.of (Localization.Away (Polynomial.X : (A ⧸ I)[X]))) ≅
      pullback (nativeExceptionalFibreChart I t) (nativeExceptionalFibreChart I s),
      k.hom ≫ pullback.fst (nativeExceptionalFibreChart I t) (nativeExceptionalFibreChart I s) =
        Spec.map (CommRingCat.ofHom (algebraMap ((A ⧸ I)[X])
          (Localization.Away (Polynomial.X : (A ⧸ I)[X])))) ≫
            Spec.map (CommRingCat.ofHom e.toRingHom) := by
  let B := nativeExceptionalChartRing I t
  let P := (A ⧸ I)[X]
  let z : B := nativeExceptionalChartQuotient I t (reesChartRatio I t s)
  let x : P := Polynomial.X
  let L := Localization.Away z
  let M := Localization.Away x
  have hs : (Submonoid.powers z).map e.toMonoidHom = Submonoid.powers x :=
    (Submonoid.map_powers e.toMonoidHom z).trans (congrArg (fun y : P => Submonoid.powers y) he)
  let h : L ≃+* M := IsLocalization.ringEquivOfRingEquiv L M e hs
  have hMap (b : B) : h (algebraMap B L b) = algebraMap P M (e b) :=
    IsLocalization.ringEquivOfRingEquiv_eq hs b
  let c : CommRingCat.of B ⟶ CommRingCat.of L := CommRingCat.ofHom (algebraMap B L)
  let d : CommRingCat.of P ⟶ CommRingCat.of M := CommRingCat.ofHom (algebraMap P M)
  let eR : CommRingCat.of B ⟶ CommRingCat.of P := CommRingCat.ofHom e.toRingHom
  let hR : CommRingCat.of L ⟶ CommRingCat.of M := CommRingCat.ofHom h.toRingHom
  have hComm : c ≫ hR = eR ≫ d := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    exact hMap
  let E : Spec (CommRingCat.of M) ≅ Spec (CommRingCat.of L) :=
    Scheme.Spec.mapIso h.toCommRingCatIso.op
  have hSpec : E.hom ≫ Spec.map c = Spec.map d ≫ Spec.map eR :=
    (Spec.map_comp c hR).symm.trans ((congrArg
      (fun r : CommRingCat.of B ⟶ CommRingCat.of M => Spec.map r) hComm).trans (Spec.map_comp eR d))
  let f₀ := nativeExceptionalFibreChart I t
  let f₁ := nativeExceptionalFibreChart I s
  let fst := pullback.fst f₀ f₁
  obtain ⟨H,hH⟩ := nativeExceptionalFibre_intersection_leftSpecIso I t s
  have hInv : H.inv ≫ fst = Spec.map c := by
    calc
      _ = H.inv ≫ (H.hom ≫ Spec.map c) :=
        congrArg (fun j : pullback f₀ f₁ ⟶ Spec (CommRingCat.of B) => H.inv ≫ j) hH.symm
      _ = _ := H.inv_hom_id_assoc _
  refine ⟨E ≪≫ H.symm, ?_⟩
  change (E.hom ≫ H.inv) ≫ fst = Spec.map d ≫ Spec.map eR
  exact (Category.assoc _ _ _).trans
    ((congrArg (fun j : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of B) => E.hom ≫ j)
      hInv).trans hSpec)

end EPIPaperI.CobleSecondBlowupChart
