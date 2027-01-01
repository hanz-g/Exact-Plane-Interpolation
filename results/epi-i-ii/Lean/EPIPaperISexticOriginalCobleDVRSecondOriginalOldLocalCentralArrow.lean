import EPIPaperISexticOriginalCobleDVRSecondOriginalOldBranchRing
import EPIPaperISexticOriginalCobleDVRSecondGlobalCentralNativeChart

/-! A native g-chart quotient of an actual affine open of the old
first fibre now lifts that open into the original global coefficient
central fibre. The first projection is the same original old
inclusion; the native local arrow is a genuine closed immersion.
No choice of a global old embedding or compatibility is asserted. -/
noncomputable section

namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits BiranII
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry

universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)

private abbrev F := originalCobleDVRFirstGlued K v
private abbrev Old := OriginalCobleGluedOldArm K
private abbrev π := originalCobleDVRSecondGlobalProjection K v
private abbrev j := originalCobleDVROldToFirst K v
private abbrev V (U : (F K v).affineOpens) := originalCobleDVRSecondAffineOldOpen K v U
private abbrev I (U : (F K v).affineOpens) := (originalCobleDVRSecondCenter K v).ideal U
private abbrev B (U : (F K v).affineOpens) (tg : actualReesIndex (I K v U)) := actualReesChart (I K v U) tg

abbrev originalCobleDVRSecondOldLocalToSecond (U : (F K v).affineOpens)
    (tg : actualReesIndex (I K v U))
    (φ : B K v U tg →+* Γ(Old K,(V K v U).val)) :
    (V K v U).val.toScheme ⟶ OriginalCobleDVRSecondGlobalRees K v :=
  (V K v U).property.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom φ) ≫
    originalCobleDVRSecondGlobalDegreeOneArrow K v U tg

theorem originalCobleDVRSecondOldNativeSpec_isClosedImmersion (U : (F K v).affineOpens)
    (tg : actualReesIndex (I K v U))
    (φ : B K v U tg →+* Γ(Old K,(V K v U).val)) (hSurj : Function.Surjective φ) :
    IsClosedImmersion (Spec.map (CommRingCat.ofHom φ)) :=
  IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom φ) hSurj

theorem originalCobleDVRSecondOldLocalToSecond_over_first (U : (F K v).affineOpens)
    (tg : actualReesIndex (I K v U))
    (φ : B K v U tg →+* Γ(Old K,(V K v U).val))
    (hφ : ∀ x : Γ(F K v,U.val),
      φ (algebraMap Γ(F K v,U.val) (B K v U tg) x) = originalCobleDVRSecondAffineReduction K v U x) :
    originalCobleDVRSecondOldLocalToSecond K v U tg φ ≫ π K v = (V K v U).val.ι ≫ j K v := by
  let A := Γ(F K v,U.val)
  let T := V K v U
  let Z := Γ(Old K,T.val)
  let r := originalCobleDVRSecondAffineReduction K v U
  let u : A →+* B K v U tg := algebraMap A (B K v U tg)
  let e := T.property.isoSpec.hom
  let s := Spec.map (CommRingCat.ofHom φ)
  let a := originalCobleDVRSecondGlobalDegreeOneArrow K v U tg
  let g := ambientNativeChartArrow (I K v U) tg
  let b := originalCobleDVRSecondGlobalReesChart K v U
  let p₀ := reesProjToBaseSpec (I K v U)
  let f := U.property.fromSpec
  have hB : b ≫ π K v = p₀ ≫ f :=
    (originalCobleDVRSecondGlobalReesChart_cartesian K v U).w.symm.trans
      (originalCobleDVRSecondNativeAffineRees_over_first K v U)
  have hG : g ≫ p₀ = Spec.map (CommRingCat.ofHom u) :=
    reesActualChart_awayι_projToBaseSpec (I K v U) tg
  have ha : a ≫ π K v = Spec.map (CommRingCat.ofHom u) ≫ f := by
    calc
      (g ≫ b) ≫ π K v = g ≫ (b ≫ π K v) := Category.assoc _ _ _
      _ = g ≫ (p₀ ≫ f) := congrArg (fun c => g ≫ c) hB
      _ = (g ≫ p₀) ≫ f := (Category.assoc _ _ _).symm
      _ = _ := congrArg (fun c => c ≫ f) hG
  have hv : T.val ≤ (j K v) ⁻¹ᵁ U.val := le_rfl
  have hr : CommRingCat.ofHom r = (j K v).appLE U.val T.val hv :=
    (CommRingCat.ofHom_hom ((j K v).app U.val)).trans (Scheme.Hom.app_eq_appLE (j K v))
  have hrSpec : Spec.map (CommRingCat.ofHom r) ≫ f = T.property.fromSpec ≫ j K v :=
    (congrArg (fun q : A ⟶ Z => Spec.map q ≫ f) hr).trans
      (IsAffineOpen.SpecMap_appLE_fromSpec (j K v) U.property T.property hv)
  have hsu : s ≫ Spec.map (CommRingCat.ofHom u) = Spec.map (CommRingCat.ofHom r) :=
    (Spec.map_comp _ _).symm.trans (congrArg Spec.map
      ((CommRingCat.ofHom_comp u φ).symm.trans (congrArg CommRingCat.ofHom (RingHom.ext hφ))))
  have he : e ≫ T.property.fromSpec = T.val.ι := T.property.isoSpec_hom_fromSpec
  calc
    (e ≫ s ≫ a) ≫ π K v = e ≫ (s ≫ (a ≫ π K v)) :=
      (Category.assoc _ _ _).trans (congrArg (fun f => e ≫ f) (Category.assoc _ _ _))
    _ = e ≫ (s ≫ (Spec.map (CommRingCat.ofHom u) ≫ f)) :=
      congrArg (fun c => e ≫ (s ≫ c)) ha
    _ = e ≫ ((s ≫ Spec.map (CommRingCat.ofHom u)) ≫ f) :=
      congrArg (fun c => e ≫ c) (Category.assoc _ _ _).symm
    _ = e ≫ (Spec.map (CommRingCat.ofHom r) ≫ f) :=
      congrArg (fun c => e ≫ (c ≫ f)) hsu
    _ = e ≫ (T.property.fromSpec ≫ j K v) := congrArg (fun c => e ≫ c) hrSpec
    _ = _ := (Category.assoc _ _ _).symm.trans (congrArg (fun c => c ≫ j K v) he)

def originalCobleDVRSecondOldLocalToCentral (U : (F K v).affineOpens)
    (tg : actualReesIndex (I K v U))
    (φ : B K v U tg →+* Γ(Old K,(V K v U).val))
    (hφ : ∀ x : Γ(F K v,U.val),
      φ (algebraMap Γ(F K v,U.val) (B K v U tg) x) = originalCobleDVRSecondAffineReduction K v U x) :
    (V K v U).val.toScheme ⟶ OriginalCobleDVRSecondCentralFibre K v :=
  pullback.lift (originalCobleDVRSecondOldLocalToSecond K v U tg φ) (V K v U).val.ι
    (originalCobleDVRSecondOldLocalToSecond_over_first K v U tg φ hφ)

theorem originalCobleDVRSecondOldLocalToCentral_over_old (U : (F K v).affineOpens)
    (tg : actualReesIndex (I K v U))
    (φ : B K v U tg →+* Γ(Old K,(V K v U).val))
    (hφ : ∀ x : Γ(F K v,U.val),
      φ (algebraMap Γ(F K v,U.val) (B K v U tg) x) = originalCobleDVRSecondAffineReduction K v U x) :
    originalCobleDVRSecondOldLocalToCentral K v U tg φ hφ ≫
        originalCobleDVRSecondCentralToOld K v = (V K v U).val.ι :=
  pullback.lift_snd _ _ _

end EPIPaperISexticProj.E0AlgebraicSpecialization
