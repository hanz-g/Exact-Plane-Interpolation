import EPIPaperISexticOriginalCobleDVRCanonicalNativeGammaUnitAffineCenter

/-! The regular parameter in the actual localized Euler chart is the
genuine total family coefficient τ. The normalized pair consequently
uses the same first/second family, not a new closed-fibre equation. -/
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
private abbrev d (t : actualReesIndex (J K v)) :=
  originalCobleDVRSelectedReesDenominator K v t (1 : Plane K)
private abbrev hd (t : actualReesIndex (J K v)) :=
  originalCobleDVRSelectedReesDenominator_degree K v t (1 : Plane K)
private abbrev B (t : actualReesIndex (J K v)) := Away (reesAlgebra.grade (J K v)) (d K v t)
private abbrev β (t : actualReesIndex (J K v)) := recoveredCobleDVRNativeSelectedChartCoeff K v (d K v t)
private abbrev τ (t : actualReesIndex (J K v)) := (β K v t) (PowerSeries.X : PowerSeries K)
private abbrev P := originalCobleDVRFirstCoefficientProjection K v

theorem originalCobleDVRCanonicalNativeGammaUnitOpen_over_coefficient
    (t : actualReesIndex (J K v)) (f : B K v t) :
    originalCobleDVRCanonicalNativeGammaUnitOpenArrow K v t f ≫ P K v =
      Spec.map (CommRingCat.ofHom ((algebraMap (B K v t) (Localization.Away f)).comp (β K v t))) := by
  let l := CommRingCat.ofHom (algebraMap (B K v t) (Localization.Away f))
  let c := CommRingCat.ofHom (β K v t)
  let j := recoveredCobleDVRNativeSelectedChart K v (d K v t) (hd K v t)
  change (Spec.map l ≫ j) ≫ P K v = Spec.map (c ≫ l)
  exact (Category.assoc _ _ _).trans
    ((congrArg (fun k => Spec.map l ≫ k)
      (recoveredCobleDVRNativeSelectedChart_over_coeff K v (d K v t) (hd K v t))).trans
      (Spec.map_comp c l).symm)

theorem originalCobleDVRCanonicalNativeGammaUnitOpen_actual_tau
    (t : actualReesIndex (J K v)) (f : B K v t) :
    let l : B K v t →+* Localization.Away f := algebraMap (B K v t) (Localization.Away f)
    (originalCobleDVRCanonicalNativeGammaUnitSections K v t f).hom.hom
      (l (τ K v t)) =
        originalCobleDVRSecondAffineTau K v (originalCobleDVRCanonicalNativeGammaUnitAffineOpen K v t f) := by
  let S := CommRingCat.of (Localization.Away f)
  let X := Spec S
  let j := recoveredCobleDVRNativeSelectedChart K v (d K v t) (hd K v t)
  let l := Spec.map (CommRingCat.ofHom (algebraMap (B K v t) (Localization.Away f)))
  let k := originalCobleDVRCanonicalNativeGammaUnitOpenArrow K v t f
  let _ : IsOpenImmersion j := recoveredCobleDVRNativeSelectedChart_openImmersion K v (d K v t) (hd K v t)
  let _ : IsOpenImmersion l := Scheme.isOpenImmersion_SpecMap_localizationAway (R := CommRingCat.of (B K v t)) f
  let _ : IsOpenImmersion k := by
    change IsOpenImmersion (l ≫ j)
    infer_instance
  let U := originalCobleDVRCanonicalNativeGammaUnitAffineOpen K v t f
  let c := CommRingCat.ofHom ((algebraMap (B K v t) (Localization.Away f)).comp (β K v t))
  let π := P K v
  let b := k.appIso (⊤ : X.Opens)
  let e := Scheme.ΓSpecIso S
  let e₀ := Scheme.ΓSpecIso (CommRingCat.of (PowerSeries K))
  let T := (PowerSeries.X : PowerSeries K)
  let w := originalCobleDVRSecondAffineTau K v U
  have hU : (⊤ : X.Opens) ≤ k ⁻¹ᵁ U.val := (k.preimage_image_eq (⊤ : X.Opens)).ge
  have hb : b.hom = k.appLE U.val ⊤ hU := k.appIso_hom' _
  have ha : π.appLE ⊤ U.val le_top ≫ b.hom = (Spec.map c).appTop := by
    have hz : (⊤ : X.Opens) ≤ (k ≫ π) ⁻¹ᵁ (⊤ : (Spec (CommRingCat.of (PowerSeries K))).Opens) :=
      hU.trans (k.preimage_mono le_top)
    calc
      _ = π.appLE ⊤ U.val le_top ≫ k.appLE U.val ⊤ hU :=
        congrArg (fun a => π.appLE ⊤ U.val le_top ≫ a) hb
      _ = (k ≫ π).appLE ⊤ ⊤ hz := Scheme.Hom.appLE_comp_appLE k π ⊤ U.val ⊤ le_top hU
      _ = (k ≫ π).appTop := (k ≫ π).appLE_eq_app
      _ = _ := congrArg Scheme.Hom.appTop (originalCobleDVRCanonicalNativeGammaUnitOpen_over_coefficient K v t f)
  have hw : b.hom w = (Spec.map c).appTop (e₀.inv T) := ConcreteCategory.congr_hom ha (e₀.inv T)
  have hread : e.hom (b.hom w) = c T :=
    (congrArg e.hom hw).trans
      ((ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality c) (e₀.inv T)).trans
        (congrArg c (e₀.inv_hom_id_apply T)))
  change b.inv (e.inv (c T)) = w
  calc
    _ = b.inv (e.inv (e.hom (b.hom w))) := congrArg (fun x => b.inv (e.inv x)) hread.symm
    _ = b.inv (b.hom w) := congrArg b.inv (e.hom_inv_id_apply (b.hom w))
    _ = _ := b.hom_inv_id_apply w

end EPIPaperISexticProj.E0AlgebraicSpecialization
