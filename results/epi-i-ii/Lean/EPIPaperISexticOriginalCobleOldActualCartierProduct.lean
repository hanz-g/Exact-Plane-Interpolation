import EPIPaperISexticOriginalCobleOldGluedSeparatorAtlas
import EPIPaperISexticOriginalCobleOldSelectedMarkedLocalCartier
import EPIPaperISexticOriginalCobleOldTotalCartierOnPuncture
import TauCeti.AlgebraicGeometry.IdealSheaf.Locality

/-! Actual global old product from equalities on genuine affine opens:
choose affine opens of the true puncture and use the twenty actual marked
separator charts. No statement about a different blow-up is used. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme.IdealSheafData
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u

private theorem principal_square_mul {R : Type u} [CommRing R] (e g : R) :
    Ideal.span (Set.singleton (e ^ 2 * g)) =
      Ideal.span (Set.singleton e) ^ 2 * Ideal.span (Set.singleton g) :=
  ((congrArg (fun I : Ideal R => I * Ideal.span (Set.singleton g))
    (Ideal.span_singleton_pow e 2)).trans
    (Ideal.span_singleton_mul_span_singleton (e ^ 2) g)).symm

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev Y := OriginalCobleGluedOldArm K
private abbrev T := (literalSexticOriginalQuotientToPlane K).ker.comap
  (originalCobleGluedOldProjection K)
private abbrev J := originalCobleOldExceptionalIdeal K
private abbrev G := originalCobleStrictTransformIdeal K
private abbrev P := (originalCobleOldPuncturedOpen K).toScheme
private abbrev k : P K ⟶ Y K := originalCobleOldPuncturedLeg K

private theorem actual_product_affine_at_puncture
    (x : Y K) (hx : x ∈ originalCobleOldPuncturedOpen K) :
    ∃ V : (Y K).affineOpens, x ∈ V.val ∧ (T K).ideal V = ((J K)^2 * G K).ideal V := by
  let _ : IsOpenImmersion (k K) :=
    inferInstanceAs (IsOpenImmersion (originalCobleOldPuncturedOpen K).ι)
  let y : P K := ⟨x,hx⟩
  obtain ⟨U,hU,hyU,_⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top y)
  let A : (P K).affineOpens := ⟨U,hU⟩
  let V : (Y K).affineOpens := ⟨(k K) ''ᵁ A.val,A.property.image_of_isOpenImmersion (k K)⟩
  refine ⟨V,⟨y,hyU,rfl⟩,?_⟩
  let e := ((k K).appIso A.val).commRingCatIsoToRingEquiv
  have hLeft : ((T K).comap (k K)).ideal A = ((T K).ideal V).comap e.symm.toRingHom :=
    ideal_comap_of_isOpenImmersion (T K) (k K) A
  have hRight : (((J K)^2 * G K).comap (k K)).ideal A =
      (((J K)^2 * G K).ideal V).comap e.symm.toRingHom :=
    ideal_comap_of_isOpenImmersion ((J K)^2 * G K) (k K) A
  have hEq := congrArg (fun I : (P K).IdealSheafData => I.ideal A)
    (originalCobleOld_total_eq_exceptional_sq_strict_on_actual_puncture K)
  exact e.symm.idealComapOrderIso.injective (hLeft.symm.trans (hEq.trans hRight))

private theorem actual_product_affine_at_point (x : Y K) :
    ∃ V : (Y K).affineOpens, x ∈ V.val ∧ (T K).ideal V = ((J K)^2 * G K).ideal V := by
  classical
  by_cases hx : x ∈ originalCobleOldPuncturedOpen K
  · exact actual_product_affine_at_puncture K x hx
  · obtain ⟨s,t,hData,hCover⟩ := originalCobleOld_glued_separator_atlas K
    have hxU : x ∈ originalCobleOldDensePuncture K ⊔
          (⨆ i : Fin 10, ⨆ j : Fin 2, (originalCobleOldSeparatorAffineOpen K (t i j) (s i)).val) :=
      hCover.ge (Opens.mem_top x)
    have hxP : x ∉ originalCobleOldDensePuncture K := hx
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp ((Opens.mem_sup.mp hxU).resolve_left hxP)
    obtain ⟨j,hj⟩ := Opens.mem_iSup.mp hi
    obtain ⟨hs,hKeep,_,hI,ht⟩ := hData i
    obtain ⟨_,_,_,_,e,g,F,_,_,hJ,hG,hT,hF,_,_,_⟩ :=
      originalCobleOldSelectedMarked_local_Cartier K i j (t i j) (s i) hs (ht j) hI hKeep
    let V := originalCobleOldSeparatorAffineOpen K (t i j) (s i)
    refine ⟨V,hj,?_⟩
    change (T K).ideal V = ((J K).ideal V)^2 * (G K).ideal V
    rw [hT,hJ,hG,hF]
    exact principal_square_mul e g

theorem originalCobleOld_total_sextic_eq_exceptional_sq_strict :
    (literalSexticOriginalQuotientToPlane K).ker.comap (originalCobleGluedOldProjection K) =
      (originalCobleOldExceptionalIdeal K)^2 * originalCobleStrictTransformIdeal K := by
  classical
  choose V hx hEq using actual_product_affine_at_point K
  have hCover : (⨆ x : Y K, (V x).val) = ⊤ :=
    top_unique (fun x _ => Opens.mem_iSup.mpr ⟨x,hx x⟩)
  exact Scheme.IdealSheafData.ext_of_iSup_eq_top V hCover hEq

end EPIPaperISexticProj.E0AlgebraicSpecialization
