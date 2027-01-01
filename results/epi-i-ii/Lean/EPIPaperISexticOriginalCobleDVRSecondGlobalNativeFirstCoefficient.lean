import EPIPaperISexticOriginalCobleDVRSecondGlobalCentralNativeChart
import EPIPaperISexticOriginalCobleDVRSecondPhysicalPrincipalContainments

/-! The actual original degree-one chart reads the first-affine section
through its canonical Rees coefficient map. This is an equality of
the actual section restriction, not just equality on closed points. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory BiranII
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev F := originalCobleDVRFirstGlued K v
private abbrev I (U : (F K v).affineOpens) := (originalCobleDVRSecondCenter K v).ideal U
private abbrev B (U : (F K v).affineOpens) (t : actualReesIndex (I K v U)) :=
  CommRingCat.of (actualReesChart (I K v U) t)
private abbrev j (U : (F K v).affineOpens) (t : actualReesIndex (I K v U)) :=
  originalCobleDVRSecondGlobalDegreeOneArrow K v U t
private abbrev p := originalCobleDVRSecondGlobalProjection K v

theorem originalCobleDVRSecondGlobalDegreeOneArrow_over_first_affine
    (U : (F K v).affineOpens) (t : actualReesIndex (I K v U)) :
    j K v U t ≫ p K v =
      Spec.map (CommRingCat.ofHom (algebraMap Γ(F K v,U.val) (actualReesChart (I K v U) t))) ≫ U.property.fromSpec := by
  let a := ambientNativeChartArrow (I K v U) t
  let b := originalCobleDVRSecondGlobalReesChart K v U
  let c := reesProjToBaseSpec (I K v U)
  let D := Γ(F K v,U.val)
  let ψ : D →+* actualReesChart (I K v U) t := algebraMap D _
  have hb : b ≫ p K v = c ≫ U.property.fromSpec :=
    (originalCobleDVRSecondGlobalReesChart_cartesian K v U).w.symm.trans
      (originalCobleDVRSecondNativeAffineRees_over_first K v U)
  have ha : a ≫ c = Spec.map (CommRingCat.ofHom ψ) :=
    reesActualChart_awayι_projToBaseSpec (I K v U) t
  change (a ≫ b) ≫ p K v = Spec.map (CommRingCat.ofHom ψ) ≫ U.property.fromSpec
  exact (Category.assoc _ _ _).trans
    ((congrArg (fun z => a ≫ z) hb).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (fun z => z ≫ U.property.fromSpec) ha)))

theorem originalCobleDVRSecondGlobalDegreeOne_first_affine_coefficient
    (U : (F K v).affineOpens) (t : actualReesIndex (I K v U))
    (h : (⊤ : (Spec (B K v U t)).Opens) ≤ (j K v U t ≫ p K v) ⁻¹ᵁ U.val)
    (s : Γ(F K v,U.val)) :
    (Scheme.ΓSpecIso (B K v U t)).hom ((j K v U t ≫ p K v).appLE U.val ⊤ h s) =
      algebraMap Γ(F K v,U.val) (actualReesChart (I K v U) t) s := by
  let R := B K v U t
  let T := Spec R
  let e := Scheme.ΓSpecIso R
  let m := j K v U t ≫ p K v
  let q : Γ(F K v,U.val) ⟶ R :=
    CommRingCat.ofHom (algebraMap Γ(F K v,U.val) (actualReesChart (I K v U) t))
  have hm : m = Spec.map q ≫ U.property.fromSpec :=
    originalCobleDVRSecondGlobalDegreeOneArrow_over_first_affine K v U t
  have ht : (isAffineOpen_top T).fromSpec = Spec.map e.inv :=
    (IsAffineOpen.fromSpec_top (X := T)).trans (Scheme.isoSpec_Spec_inv R)
  have hf : Spec.map (m.appLE U.val ⊤ h) ≫ U.property.fromSpec =
      (isAffineOpen_top T).fromSpec ≫ m :=
    IsAffineOpen.SpecMap_appLE_fromSpec m U.property (isAffineOpen_top T) h
  have hq : Spec.map (q ≫ e.inv) ≫ U.property.fromSpec =
      (isAffineOpen_top T).fromSpec ≫ m := by
    calc
      _ = Spec.map e.inv ≫ (Spec.map q ≫ U.property.fromSpec) := by
        rw [Spec.map_comp, Category.assoc]
      _ = Spec.map e.inv ≫ m := congrArg (fun z => Spec.map e.inv ≫ z) hm.symm
      _ = _ := congrArg (fun z => z ≫ m) ht.symm
  let _ : IsOpenImmersion U.property.fromSpec := IsAffineOpen.isOpenImmersion_fromSpec U.property
  have hApp : m.appLE U.val ⊤ h = q ≫ e.inv :=
    Spec.map_injective ((cancel_mono U.property.fromSpec).mp (hf.trans hq.symm))
  exact (congrArg e.hom (ConcreteCategory.congr_hom hApp s)).trans
    (Iso.inv_hom_id_apply _ _)

end EPIPaperISexticProj.E0AlgebraicSpecialization
