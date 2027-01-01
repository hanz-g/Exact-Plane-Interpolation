import EPIPaperISexticOriginalCobleGammaJNativeALocalRange
import EPIPaperISexticOriginalCobleGammaJNativePunctureRange

/-! Regular-principal atlas for the original exceptional image ideal on
the actual closed Gamma. Its binary A generator is the already proved
native P20 coefficient, and the true old puncture has generator one. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme.IdealSheafData
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

private abbrev X := Proj (grade K)
private abbrev G := OriginalCobleActualStrictTransform K
private abbrev J := originalCobleOldExceptionalOnActualGamma K
private abbrev I := originalCobleGammaBinaryOldIdeal K
private abbrev A := originalCobleGammaBinaryNativeAffA K
private abbrev B := originalCobleGammaBinaryP20PuncturedOpen K

private theorem binary_regularPrincipalAt (x : X K) :
    ∃ V : (X K).affineOpens, x ∈ V.val ∧
      ∃ a : Γ(X K,V.val), IsRegular a ∧ (I K).ideal V = Ideal.span (Set.singleton a) := by
  have hCov : (A K).val ⊔ B K = ⊤ :=
    (congrArg (fun U : (X K).Opens => U ⊔ B K) (originalCobleGammaBinaryNativeAffA_open K)).trans
      (original_Coble_Gamma_binary_A_and_P20_old_punctured_cover K)
  have hx : x ∈ (A K).val ⊔ B K := hCov.ge (Opens.mem_top x)
  change x ∈ (A K).val ∨ x ∈ B K at hx
  rcases hx with hA | hB
  · let _ : IsIntegral (X K) := literalSexticOriginalSource_isIntegral K
    let _ : Nonempty (A K).val := ⟨⟨x,hA⟩⟩
    exact ⟨A K,hA,originalCobleGammaBinaryNativeAffA_P20 K,
      isRegular_iff_ne_zero.mpr (original_Coble_Gamma_binary_A_native_P20_ne_zero K),
      original_Coble_Gamma_binary_A_old_ideal_eq_native_span K⟩
  · obtain ⟨V,hVA,hxV,hVB⟩ := exists_isAffineOpen_mem_and_subset hB
    let U : (X K).affineOpens := ⟨V,hVA⟩
    have hI : (originalCobleOldExceptionalIdeal K).comap (originalCobleGammaBinaryToOld K) = I K :=
      (originalCobleOldExceptionalIdeal K).comap_comp (originalCobleStrictTransformIsoSource K).inv
        (originalCobleActualStrictTransformInclusion K)
    have hUnit : (I K).sections V = ⊤ :=
      (congrArg (fun D : (X K).IdealSheafData => D.sections V) hI).symm.trans
        (original_Coble_Gamma_binary_old_ideal_unit_on_P20_puncture K V hVB)
    exact ⟨U,hxV,1,isRegular_one,((I K).sections_eq_ideal U).symm.trans
      (hUnit.trans Ideal.span_singleton_one.symm)⟩

theorem original_Coble_Gamma_old_image_ideal_regular_principal_at (x : G K) :
    ∃ W : (G K).affineOpens, x ∈ W.val ∧
      ∃ a : Γ(G K,W.val), IsRegular a ∧ (J K).ideal W = Ideal.span (Set.singleton a) := by
  let e := originalCobleStrictTransformIsoSource K
  let f : X K ⟶ G K := e.inv
  let _ : IsIso f := e.isIso_inv
  let _ : IsOpenImmersion f := IsOpenImmersion.of_isIso f
  obtain ⟨V,hV,c,hc,hI⟩ := binary_regularPrincipalAt K (e.hom x)
  let W : (G K).affineOpens := ⟨f ''ᵁ V.val,V.property.image_of_isOpenImmersion f⟩
  have hx : f (e.hom x) = x :=
    (Scheme.Hom.comp_apply e.hom f x).symm.trans
      (congrArg (fun q : G K ⟶ G K => q x) e.hom_inv_id)
  let E : Γ(G K,W.val) ≅ Γ(X K,V.val) := f.appIso V.val
  let b : Γ(G K,W.val) := E.inv c
  have hb : IsRegular b := by
    apply (Commute.isRegular_iff (fun a => mul_comm b a)).mpr
    intro y z hyz
    apply (ConcreteCategory.bijective_of_isIso E.hom).1
    apply hc.left
    have hb' : E.hom b = c := E.inv_hom_id_apply c
    have hm := congrArg (fun a : Γ(G K,W.val) => E.hom a) hyz
    rw [map_mul,map_mul,hb'] at hm
    exact hm
  have he : ((J K).ideal W).comap E.inv.hom = Ideal.span (Set.singleton c) :=
    (ideal_comap_of_isOpenImmersion (J K) f V).symm.trans hI
  refine ⟨W,⟨e.hom x,hV,hx⟩,b,hb,?_⟩
  have hs : Function.Surjective E.inv.hom := (ConcreteCategory.bijective_of_isIso E.inv).2
  calc
    (J K).ideal W = (((J K).ideal W).comap E.inv.hom).map E.inv.hom :=
      (Ideal.map_comap_of_surjective E.inv.hom hs _).symm
    _ = (Ideal.span (Set.singleton c)).map E.inv.hom := congrArg (Ideal.map E.inv.hom) he
    _ = Ideal.span (Set.singleton b) :=
      (Ideal.map_span E.inv.hom _).trans (congrArg Ideal.span Set.image_singleton)

end EPIPaperISexticProj.E0AlgebraicSpecialization
