import EPIPaperISexticOriginalCobleDVRSecondOriginalGlobalCentralFibre
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop

/-! On every genuine degree-one chart of the original global second
Rees, the coefficient map is the original affine coefficient map
followed by the canonical native coefficient inclusion. The ideal of
the actual central fibre is therefore the principal ideal of that
same τ, not a new quotient or substituted parameter. -/
noncomputable section

namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits BiranII
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry

universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)

private abbrev F := originalCobleDVRFirstGlued K v
private abbrev π := originalCobleDVRSecondGlobalProjection K v
private abbrev p := originalCobleDVRFirstCoefficientProjection K v
private abbrev I (U : (F K v).affineOpens) := (originalCobleDVRSecondCenter K v).ideal U

theorem originalCobleDVRSecondAffineCoeff_Spec_over_base (U : (F K v).affineOpens) :
    Spec.map (CommRingCat.ofHom (originalCobleDVRSecondAffineCoeff K v U)) =
      U.property.fromSpec ≫ p K v := by
  let R := CommRingCat.of (PowerSeries K)
  let T := Spec R
  let D := Γ(F K v,U.val)
  let q : F K v ⟶ T := p K v
  let u : Γ(T,⊤) ⟶ D := q.appLE ⊤ U.val le_top
  let e := Scheme.ΓSpecIso R
  have hr : (isAffineOpen_top T).fromSpec = Spec.map e.inv :=
    (IsAffineOpen.fromSpec_top (X := T)).trans (Scheme.isoSpec_Spec_inv R)
  calc
    Spec.map (CommRingCat.ofHom (originalCobleDVRSecondAffineCoeff K v U)) =
        Spec.map (e.inv ≫ u) := congrArg Spec.map (CommRingCat.ofHom_hom (e.inv ≫ u))
    _ = Spec.map u ≫ Spec.map e.inv := Spec.map_comp _ _
    _ = Spec.map u ≫ (isAffineOpen_top T).fromSpec := congrArg (fun f => Spec.map u ≫ f) hr.symm
    _ = U.property.fromSpec ≫ q :=
      IsAffineOpen.SpecMap_appLE_fromSpec q (isAffineOpen_top T) U.property le_top

abbrev originalCobleDVRSecondGlobalDegreeOneArrow (U : (F K v).affineOpens)
    (t : actualReesIndex (I K v U)) :
    Spec (CommRingCat.of (actualReesChart (I K v U) t)) ⟶ OriginalCobleDVRSecondGlobalRees K v :=
  ambientNativeChartArrow (I K v U) t ≫ originalCobleDVRSecondGlobalReesChart K v U

abbrev originalCobleDVRSecondGlobalDegreeOneCoeff (U : (F K v).affineOpens)
    (t : actualReesIndex (I K v U)) : PowerSeries K →+* actualReesChart (I K v U) t :=
  (algebraMap Γ(F K v,U.val) (actualReesChart (I K v U) t)).comp
    (originalCobleDVRSecondAffineCoeff K v U)

theorem originalCobleDVRSecondGlobalDegreeOneArrow_over_coeff (U : (F K v).affineOpens)
    (t : actualReesIndex (I K v U)) :
    originalCobleDVRSecondGlobalDegreeOneArrow K v U t ≫ (π K v ≫ p K v) =
      Spec.map (CommRingCat.ofHom (originalCobleDVRSecondGlobalDegreeOneCoeff K v U t)) := by
  let h := ambientNativeChartArrow (I K v U) t
  let j := originalCobleDVRSecondGlobalReesChart K v U
  let b := reesProjToBaseSpec (I K v U)
  let i := U.property.fromSpec
  let A := Γ(F K v,U.val)
  let B := actualReesChart (I K v U) t
  let ψ : A →+* B := algebraMap A B
  let ρ := originalCobleDVRSecondAffineCoeff K v U
  have hJ : j ≫ π K v = b ≫ i :=
    (originalCobleDVRSecondGlobalReesChart_cartesian K v U).w.symm.trans
      (originalCobleDVRSecondNativeAffineRees_over_first K v U)
  have hH : h ≫ b = Spec.map (CommRingCat.ofHom ψ) :=
    reesActualChart_awayι_projToBaseSpec (I K v U) t
  have hI : i ≫ p K v = Spec.map (CommRingCat.ofHom ρ) :=
    (originalCobleDVRSecondAffineCoeff_Spec_over_base K v U).symm
  have e₀ : (h ≫ j) ≫ (π K v ≫ p K v) = h ≫ ((j ≫ π K v) ≫ p K v) :=
    (Category.assoc _ _ _).trans (congrArg (fun f => h ≫ f) (Category.assoc _ _ _).symm)
  have e₁ : h ≫ ((j ≫ π K v) ≫ p K v) = h ≫ ((b ≫ i) ≫ p K v) :=
    congrArg (fun f => h ≫ (f ≫ p K v)) hJ
  have e₂ : h ≫ ((b ≫ i) ≫ p K v) = (h ≫ b) ≫ (i ≫ p K v) :=
    (congrArg (fun f => h ≫ f) (Category.assoc _ _ _)).trans (Category.assoc _ _ _).symm
  let r : Spec (CommRingCat.of B) ⟶ Spec A := Spec.map (CommRingCat.ofHom ψ)
  let q : Spec A ⟶ Spec (CommRingCat.of (PowerSeries K)) := Spec.map (CommRingCat.ofHom ρ)
  have e₃ : (h ≫ b) ≫ (i ≫ p K v) = r ≫ q :=
    (congrArg (fun f : Spec (CommRingCat.of B) ⟶ Spec A => f ≫ (i ≫ p K v)) hH).trans
      (congrArg (fun f : Spec A ⟶ Spec (CommRingCat.of (PowerSeries K)) => r ≫ f) hI)
  have e₄ : r ≫ q = Spec.map (CommRingCat.ofHom (ψ.comp ρ)) :=
    (Spec.map_comp (CommRingCat.ofHom ρ) (CommRingCat.ofHom ψ)).symm.trans
      (congrArg Spec.map (CommRingCat.ofHom_comp ρ ψ).symm)
  exact e₀.trans (e₁.trans (e₂.trans (e₃.trans e₄)))

theorem originalCobleDVRSecondGlobalCentral_ideal_on_degreeOne (U : (F K v).affineOpens)
    (t : actualReesIndex (I K v U)) :
    let B := CommRingCat.of (actualReesChart (I K v U) t)
    let w := originalCobleDVRSecondGlobalDegreeOneCoeff K v U t (PowerSeries.X : PowerSeries K)
    (originalCobleDVRSecondCentralToGlobal K v).ker.comap
        (originalCobleDVRSecondGlobalDegreeOneArrow K v U t) =
      Scheme.IdealSheafData.ofIdealTop
        ((Ideal.span (Set.singleton w)).map (Scheme.ΓSpecIso B).inv.hom) := by
  let R := CommRingCat.of (PowerSeries K)
  let B := CommRingCat.of (actualReesChart (I K v U) t)
  let D := Ideal.span (Set.singleton (PowerSeries.X : PowerSeries K))
  let H := Scheme.IdealSheafData.ofIdealTop (D.map (Scheme.ΓSpecIso R).inv.hom)
  let f := originalCobleDVRSecondGlobalDegreeOneArrow K v U t
  let q := originalCobleDVRSecondGlobalDegreeOneCoeff K v U t
  let g : R ⟶ B := CommRingCat.ofHom q
  let e := (Scheme.ΓSpecIso B).inv.hom
  have hD : (originalCobleDVRSecondCentralToGlobal K v).ker = H.comap (π K v ≫ p K v) :=
    originalCobleDVRSecondCentral_kernel_is_tau K v
  have hF : f ≫ (π K v ≫ p K v) = Spec.map g :=
    originalCobleDVRSecondGlobalDegreeOneArrow_over_coeff K v U t
  have hJ : D.map g.hom = Ideal.span (Set.singleton (q (PowerSeries.X : PowerSeries K))) :=
    (Ideal.map_span g.hom (Set.singleton (PowerSeries.X : PowerSeries K))).trans
      (congrArg Ideal.span Set.image_singleton)
  calc
    _ = (H.comap (π K v ≫ p K v)).comap f :=
      congrArg (fun T : (OriginalCobleDVRSecondGlobalRees K v).IdealSheafData => T.comap f) hD
    _ = H.comap (f ≫ (π K v ≫ p K v)) := (Scheme.IdealSheafData.comap_comp H _ _).symm
    _ = H.comap (Spec.map g) := congrArg (fun a => H.comap a) hF
    _ = Scheme.IdealSheafData.ofIdealTop ((D.map g.hom).map e) :=
      Scheme.IdealSheafData.comap_ofIdealTop_map_ΓSpecIso_inv g D
    _ = _ := congrArg (fun J : Ideal B => Scheme.IdealSheafData.ofIdealTop (J.map e)) hJ

end EPIPaperISexticProj.E0AlgebraicSpecialization
