import EPIPaperISexticOriginalCobleDVRSecondAxisNativeCoefficients

/-! The native coefficient quotient map is exactly the scheme-section
pullback on its true affine Γ chart. This comparison uses the actual
closed inclusion into the original first family, not a chosen algebra
map with the same value on points. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev Y := originalCobleDVRFirstGlued K v
private abbrev D (U : (Y K v).affineOpens) := OriginalCobleDVRSecondCentreAffineRing K v U
private abbrev J (U : (Y K v).affineOpens) := (originalCobleDVRSecondCenter K v).ideal U

theorem originalCobleDVRSecondCentreActual_affine_pullback_read
    (U : (Y K v).affineOpens) {Z : Scheme.{u}} (π : Y K v ⟶ Z)
    (V : Z.Opens) (hAff : IsAffineOpen V) (hU : U.val≤π⁻¹ᵁ V)
    (hV : ⊤ ≤ ((originalCobleDVRSecondCenterAffineChart K v U ≫
      originalCobleDVRSecondCenterInclusion K v) ≫ π) ⁻¹ᵁ V)
    (s : Γ(Z,V)) :
    Ideal.Quotient.mk (J K v U) (π.appLE V U.val hU s) =
      (Scheme.ΓSpecIso (CommRingCat.of (D K v U))).hom
        (((originalCobleDVRSecondCenterAffineChart K v U ≫
            originalCobleDVRSecondCenterInclusion K v) ≫ π).appLE V ⊤ hV s) := by
  let B := CommRingCat.of (D K v U)
  let T := Spec B
  let e := Scheme.ΓSpecIso B
  let q := CommRingCat.ofHom (Ideal.Quotient.mk (J K v U))
  let f := π.appLE V U.val hU
  let k := originalCobleDVRSecondCenterAffineChart K v U ≫ originalCobleDVRSecondCenterInclusion K v
  let m := k ≫ π
  have hk : k=Spec.map q ≫ U.property.fromSpec :=
    originalCobleDVRSecondCenterAffineChart_over_first K v U
  have hf : Spec.map f ≫ hAff.fromSpec = U.property.fromSpec ≫ π :=
    IsAffineOpen.SpecMap_appLE_fromSpec π hAff U.property hU
  have ht : (isAffineOpen_top T).fromSpec = Spec.map e.inv :=
    (IsAffineOpen.fromSpec_top (X := T)).trans (Scheme.isoSpec_Spec_inv B)
  have hm : Spec.map (m.appLE V ⊤ hV) ≫ hAff.fromSpec = (isAffineOpen_top T).fromSpec ≫ m :=
    IsAffineOpen.SpecMap_appLE_fromSpec m hAff (isAffineOpen_top T) hV
  have hfq : Spec.map (f ≫ q ≫ e.inv) ≫ hAff.fromSpec =
      Spec.map e.inv ≫ Spec.map q ≫ (Spec.map f ≫ hAff.fromSpec) := by
    simp only [Spec.map_comp,Category.assoc]
  have hfq' : Spec.map (f ≫ q ≫ e.inv) ≫ hAff.fromSpec = (isAffineOpen_top T).fromSpec ≫ m := by
    calc
      _ = _ := hfq
      _ = Spec.map e.inv ≫ Spec.map q ≫ (U.property.fromSpec ≫ π) :=
        congrArg (fun w => Spec.map e.inv ≫ Spec.map q ≫ w) hf
      _ = Spec.map e.inv ≫ m :=
        congrArg (fun z => Spec.map e.inv ≫ z)
          ((Category.assoc (Spec.map q) U.property.fromSpec π).symm.trans
            (congrArg (fun z => z ≫ π) hk.symm))
      _ = _ := congrArg (fun w => w ≫ m) ht.symm
  have hApp : m.appLE V ⊤ hV = f ≫ q ≫ e.inv :=
    Spec.map_injective ((cancel_mono hAff.fromSpec).mp (hm.trans hfq'.symm))
  symm
  exact (congrArg e.hom (ConcreteCategory.congr_hom hApp s)).trans
    (Iso.inv_hom_id_apply _ _)

end EPIPaperISexticProj.E0AlgebraicSpecialization
