import EPIPaperISexticOriginalCobleDVRCanonicalNativeGammaUnitAffineTau

/-! The canonical unit-cut section isomorphism and its literal native
Spec chart agree as morphisms over the original first family. This
keeps track of the precise coordinate isomorphism used when comparing
the two Γ_A section reads, not an arbitrary iso of the same open. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory
open BiranII EPIOneMarkedRees HomogeneousLocalization
open EPIPaperI.CriticalActualRelativeTenMarkCenter (center Plane)
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev J := center (originalCobleDVRMarkedArc K v)
private abbrev d (t : actualReesIndex (J K v)) := originalCobleDVRSelectedReesDenominator K v t 1
private abbrev hD (t : actualReesIndex (J K v)) :=
  originalCobleDVRSelectedReesDenominator_degree K v t (1 : Plane K)
private abbrev B (t : actualReesIndex (J K v)) := Away (reesAlgebra.grade (J K v)) (d K v t)
private abbrev Y := originalCobleDVRFirstGlued K v

theorem originalCobleDVRCanonicalNativeGammaUnitSections_over_first
    (t : actualReesIndex (J K v)) (f : B K v t) :
    let U := originalCobleDVRCanonicalNativeGammaUnitAffineOpen K v t f
    let E := originalCobleDVRCanonicalNativeGammaUnitSections K v t f
    Spec.map E.inv ≫ U.property.fromSpec =
      originalCobleDVRCanonicalNativeGammaUnitOpenArrow K v t f := by
  let A := CommRingCat.of (Localization.Away f)
  let X := Spec A
  let U := originalCobleDVRCanonicalNativeGammaUnitAffineOpen K v t f
  let k := originalCobleDVRCanonicalNativeGammaUnitOpenArrow K v t f
  let l := Spec.map (CommRingCat.ofHom (algebraMap (B K v t) (Localization.Away f)))
  let j := recoveredCobleDVRNativeSelectedChart K v (d K v t) (hD K v t)
  let _ : IsOpenImmersion l := Scheme.isOpenImmersion_SpecMap_localizationAway (R := CommRingCat.of (B K v t)) f
  let _ : IsOpenImmersion j := recoveredCobleDVRNativeSelectedChart_openImmersion K v (d K v t) (hD K v t)
  let _ : IsOpenImmersion k := by change IsOpenImmersion (l ≫ j); infer_instance
  let E := originalCobleDVRCanonicalNativeGammaUnitSections K v t f
  let e := k.appIso (⊤ : X.Opens)
  let b := Scheme.ΓSpecIso A
  have hU : (⊤ : X.Opens) ≤ k ⁻¹ᵁ U.val := (k.preimage_image_eq (⊤ : X.Opens)).ge
  have hb : e.hom = k.appLE U.val ⊤ hU := k.appIso_hom' _
  have hk : Spec.map e.hom ≫ U.property.fromSpec = (isAffineOpen_top X).fromSpec ≫ k :=
    (congrArg (fun z => Spec.map z ≫ U.property.fromSpec) hb).trans
      (IsAffineOpen.SpecMap_appLE_fromSpec k U.property (isAffineOpen_top X) hU)
  have hTop : (isAffineOpen_top X).fromSpec = Spec.map b.inv :=
    (IsAffineOpen.fromSpec_top (X := X)).trans (Scheme.isoSpec_Spec_inv A)
  have he : Spec.map b.hom ≫ Spec.map b.inv = 𝟙 X :=
    (Spec.map_comp b.inv b.hom).symm.trans
      ((congrArg Spec.map b.inv_hom_id).trans (Spec.map_id _))
  change Spec.map (e.hom ≫ b.hom) ≫ U.property.fromSpec = k
  calc
    _ = (Spec.map b.hom ≫ Spec.map e.hom) ≫ U.property.fromSpec :=
      congrArg (fun z => z ≫ U.property.fromSpec) (Spec.map_comp e.hom b.hom)
    _ = Spec.map b.hom ≫ ((isAffineOpen_top X).fromSpec ≫ k) := (Category.assoc _ _ _).trans
      (congrArg (fun z => Spec.map b.hom ≫ z) hk)
    _ = Spec.map b.hom ≫ Spec.map b.inv ≫ k :=
      congrArg (fun z => Spec.map b.hom ≫ z ≫ k) hTop
    _ = k := (Category.assoc _ _ _).symm.trans
      ((congrArg (fun z => z ≫ k) he).trans (Category.id_comp _))

end EPIPaperISexticProj.E0AlgebraicSpecialization
