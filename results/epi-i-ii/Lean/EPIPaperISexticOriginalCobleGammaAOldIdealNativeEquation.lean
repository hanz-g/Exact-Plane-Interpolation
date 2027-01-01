import EPIPaperISexticOriginalCobleGammaP20AStructuralReadback
import TauCeti.AlgebraicGeometry.IdealSheaf.Module

/-! The old pulled ideal has the same native principal equation
P20/Z^20 on the actual A open in binary Proj. This compares ideals,
not just their zero loci, using the actual open immersion. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.IdealSheafData
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

private abbrev X := Proj (grade K)
private abbrev S := Spec (CommRingCat.of (SrcA K))
private abbrev i : (S K) ⟶ X K := literalSourceChartInclusion K 0
private abbrev Z := Proj.basicOpen (grade K) (coordZ K)

private instance actualGammaBinaryA_isOpenImmersion : IsOpenImmersion (i K) :=
  literalSourceChartInclusion_isOpenImmersion K 0

abbrev originalCobleGammaBinaryOldIdeal : (X K).IdealSheafData :=
  (originalCobleOldExceptionalOnActualGamma K).comap (originalCobleStrictTransformIsoSource K).inv

def originalCobleGammaBinaryNativeAffA : (X K).affineOpens :=
  ⟨(i K) ''ᵁ ⊤,(isAffineOpen_top (S K)).image_of_isOpenImmersion (i K)⟩

omit [CharZero K] [IsAlgClosed K] in
theorem originalCobleGammaBinaryNativeAffA_open :
    (originalCobleGammaBinaryNativeAffA K).val = Proj.basicOpen (grade K) (formA K) :=
  (i K).image_top_eq_opensRange.trans (Proj.opensRange_awayι (grade K) (formA K)
    (formA_grade K) (by decide : 0 < (6 : ℕ)))

omit [CharZero K] [IsAlgClosed K] in
theorem originalCobleGammaBinaryNativeAffA_le_Z :
    (originalCobleGammaBinaryNativeAffA K).val ≤ Z K :=
  (originalCobleGammaBinaryNativeAffA_open K).le.trans
    ((originalCobleGammaBinaryCover_A_overlap K).le.trans inf_le_right)

def originalCobleGammaBinaryNativeAffA_P20 :
    Γ(X K,(originalCobleGammaBinaryNativeAffA K).val) :=
  (X K).presheaf.map (homOfLE (originalCobleGammaBinaryNativeAffA_le_Z K)).op
    (Proj.awayToSection (grade K) (coordZ K) (originalCobleGammaP20_Z_degreeZero K))

private theorem i_eq_native_A :
    i K = originalGammaAtoBinary K := by
  change i K = (i K ≫ (originalCobleStrictTransformIsoSource K).inv) ≫
    (originalCobleStrictTransformIsoSource K).hom
  rw [Category.assoc,Iso.inv_hom_id,Category.comp_id]

theorem original_Coble_Gamma_binary_A_P20_maps_to_old_generator :
    ((i K).appIso ⊤).hom (originalCobleGammaBinaryNativeAffA_P20 K) =
      originalCobleOldGammaTwentyFactorASection K := by
  let j := i K
  let _ : IsOpenImmersion j := actualGammaBinaryA_isOpenImmersion K
  let h := originalCobleGammaBinaryNativeAffA_le_Z K
  let q := (Proj.awayToSection (grade K) (coordZ K) (originalCobleGammaP20_Z_degreeZero K))
  let e := (Scheme.Hom.preimage_image_eq j (⊤ : (S K).Opens)).ge
  let e' := e.trans ((TopologicalSpace.Opens.map j.base).map (homOfLE h)).le
  have H : (X K).presheaf.map (homOfLE h).op ≫ (j.appIso ⊤).hom = j.appLE (Z K) ⊤ e' :=
    (congrArg (fun u => (X K).presheaf.map (homOfLE h).op ≫ u) (j.appIso_hom' ⊤)).trans
      (j.map_appLE e (homOfLE h).op)
  change (j.appIso ⊤).hom ((X K).presheaf.map (homOfLE h).op q) = _
  exact (ConcreteCategory.congr_hom H q).trans
    ((ConcreteCategory.congr_hom (@Scheme.Hom.congr_appLE _ _ j (originalGammaAtoBinary K)
        (i_eq_native_A K) (Z K) ⊤ e' (original_Coble_Gamma_A_maps_into_binary_Z K)) q).trans
      (original_Coble_Gamma_A_native_P20_is_old_exceptional_generator K))

theorem original_Coble_Gamma_binary_A_old_ideal_eq_native_span :
    (originalCobleGammaBinaryOldIdeal K).ideal (originalCobleGammaBinaryNativeAffA K) =
      Ideal.span (Set.singleton (originalCobleGammaBinaryNativeAffA_P20 K)) := by
  let I := originalCobleGammaBinaryOldIdeal K
  let W := originalCobleGammaBinaryNativeAffA K
  let O : (S K).affineOpens := ⟨⊤,isAffineOpen_top (S K)⟩
  let j := i K
  let _ : IsOpenImmersion j := actualGammaBinaryA_isOpenImmersion K
  let E : Γ(X K,W.val) ≅ Γ(S K,O.val) := j.appIso O.val
  let g := originalCobleOldGammaTwentyFactorASection K
  let c := originalCobleGammaBinaryNativeAffA_P20 K
  have hJ : I.comap j = ofIdealTop (Ideal.span (Set.singleton g)) :=
    ((originalCobleOldExceptionalOnActualGamma K).comap_comp j
      (originalCobleStrictTransformIsoSource K).inv).symm.trans
        (originalCobleOldGamma_A_exceptional_eq_twenty_factor K)
  have hO : (I.comap j).ideal O = Ideal.span (Set.singleton g) := by
    calc
      _ = (I.comap j).sections (⊤ : (S K).Opens) := ((I.comap j).sections_eq_ideal O).symm
      _ = _ := by rw [hJ,sections_ofIdealTop_top]
  have hW : (I.comap j).ideal O = (I.ideal W).comap E.inv.hom :=
    I.ideal_comap_of_isOpenImmersion j O
  have hSurj : Function.Surjective E.inv.hom := (ConcreteCategory.bijective_of_isIso E.inv).2
  have hc : E.hom c = g := original_Coble_Gamma_binary_A_P20_maps_to_old_generator K
  have hInv : E.inv.hom g = c := (congrArg E.inv.hom hc).symm.trans (E.hom_inv_id_apply c)
  calc
    I.ideal W = ((I.ideal W).comap E.inv.hom).map E.inv.hom :=
      (Ideal.map_comap_of_surjective E.inv.hom hSurj _).symm
    _ = (Ideal.span (Set.singleton g)).map E.inv.hom :=
      congrArg (Ideal.map E.inv.hom) (hW.symm.trans hO)
    _ = Ideal.span (Set.singleton c) :=
      (Ideal.map_span E.inv.hom (Set.singleton g)).trans
        (congrArg Ideal.span ((Set.image_singleton (f := ⇑(E.inv.hom)) (a := g)).trans
          (congrArg Set.singleton hInv)))

end EPIPaperISexticProj.E0AlgebraicSpecialization
