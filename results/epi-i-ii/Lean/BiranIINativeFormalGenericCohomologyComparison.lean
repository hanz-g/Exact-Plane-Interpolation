import BiranIINativeSchemeIsoPullbackCohomology
import BiranIINativeIteratedScalarPullbackSections
import BiranIINativeFormalGenericGroundSections

/-! Genuine fraction fibre of the actual formal trait compared to the
actual iterated marked pullback of b over the same base E. Retain the
two actual arrows, actual module iso and all-degree ground cohomology;
transfer exactly the given iterated higher-zero property. -/
namespace BiranII.NativeFormalGenericCohomologyComparison
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open BiranII.NativeSchemeIsoPullbackCohomology
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable (k : Type u) [Field k]
local notation "PS" => (PowerSeries k)
local notation "Kη" => (FractionRing PS)
local notation "iη" => (Spec.map (CommRingCat.ofHom (algebraMap PS Kη)))

private def actual_two_to_one_pullback_along_iso
    {G W X Y : Scheme.{u}} (j : W ⟶ G) (i : X ⟶ W)
    (v : Y ⟶ G) (e : X ≅ Y) (h : e.hom ≫ v = i ≫ j) (M : G.Modules) :
    (Scheme.Modules.pullback i).obj ((Scheme.Modules.pullback j).obj M) ≅
      (Scheme.Modules.pullback e.hom).obj ((Scheme.Modules.pullback v).obj M) :=
  (pullbackComp i j).app M ≪≫ (pullbackCongr h.symm).app M ≪≫
    ((pullbackComp e.hom v).app M).symm

def NativeIteratedFormalHigherZero
    {G X E : Scheme.{u}} (b : G ⟶ X) (pE : X ⟶ E)
    (l : Spec (CommRingCat.of PS) ⟶ E) (M : G.Modules) : Prop :=
    let Feta := pullback b (pullback.fst pE (iη ≫ l))
    let jF : Feta ⟶ G := pullback.fst b (pullback.fst pE (iη ≫ l))
    ∀ d : ℕ, Subsingleton (Cohomology ((Scheme.Modules.pullback jF).obj M) (d+2))

def NativeFormalGenericCohomologyComparisonResult
    {G X E : Scheme.{u}} (b : G ⟶ X) (pE : X ⟶ E)
    (l : Spec (CommRingCat.of PS) ⟶ E) (M : G.Modules) : Prop :=
    let jA := pullback.fst (b ≫ pE) l
    let pA := pullback.snd (b ≫ pE) l
    let MA := (Scheme.Modules.pullback jA).obj M
    let Xeta := pullback pA iη
    let jeta := pullback.fst pA iη
    let reta := pullback.snd pA iη
    let MηFormal := (Scheme.Modules.pullback jeta).obj MA
    let feta := pullback.fst pE (iη ≫ l)
    let Feta := pullback b feta
    let jF := pullback.fst b feta
    let rF := pullback.snd b feta ≫ pullback.snd pE (iη ≫ l)
    let MF := (Scheme.Modules.pullback jF).obj M
    let _ : Xeta.Over (Spec (CommRingCat.of Kη)) := ⟨reta⟩
    let _ : Feta.Over (Spec (CommRingCat.of Kη)) := ⟨rF⟩
    ∃ eeta : Xeta ≅ Feta,
      eeta.hom ≫ jF = jeta ≫ jA ∧ eeta.hom ≫ rF = reta ∧
      Nonempty (MηFormal ≅ (Scheme.Modules.pullback eeta.hom).obj MF) ∧
      (∀ q : ℕ, Nonempty (Cohomology MηFormal q ≃ₗ[Kη] Cohomology MF q)) ∧
      (∀ d : ℕ, Subsingleton (Cohomology MηFormal (d+2)))

theorem actual_native_formal_generic_cohomology_comparison
    {G X E : Scheme.{u}} (b : G ⟶ X) (pE : X ⟶ E)
    (l : Spec (CommRingCat.of PS) ⟶ E) (M : G.Modules)
    (hHigher : NativeIteratedFormalHigherZero k b pE l M) :
    NativeFormalGenericCohomologyComparisonResult k b pE l M := by
  unfold NativeFormalGenericCohomologyComparisonResult
  intro jA pA MA Xeta jeta reta MηFormal feta Feta jF rF MF overEta overF
  let _ : Xeta.Over (Spec (CommRingCat.of Kη)) := overEta
  let _ : Feta.Over (Spec (CommRingCat.of Kη)) := overF
  have Hf : IsPullback jF rF (b ≫ pE) (iη ≫ l) :=
    (IsPullback.of_hasPullback b feta).paste_vert (IsPullback.of_hasPullback pE (iη ≫ l))
  have HA : IsPullback jA pA (b ≫ pE) l := IsPullback.of_hasPullback (b ≫ pE) l
  have Heta : IsPullback (jeta ≫ jA) reta (b ≫ pE) (iη ≫ l) :=
    ((IsPullback.of_hasPullback pA iη).flip.paste_vert HA.flip).flip
  let eeta : Xeta ≅ Feta := Heta.isoPullback ≪≫ Hf.isoPullback.symm
  have hJeta : eeta.hom ≫ jF = jeta ≫ jA := by
    change (Heta.isoPullback.hom ≫ Hf.isoPullback.inv) ≫ jF = _
    rw [Category.assoc,Hf.isoPullback_inv_fst,Heta.isoPullback_hom_fst]
  have hReta : eeta.hom ≫ rF = reta := by
    change (Heta.isoPullback.hom ≫ Hf.isoPullback.inv) ≫ rF = _
    rw [Category.assoc,Hf.isoPullback_inv_snd,Heta.isoPullback_hom_snd]
  let eM : MηFormal ≅ (Scheme.Modules.pullback eeta.hom).obj MF :=
    actual_two_to_one_pullback_along_iso jA jeta jF eeta hJeta M
  let _ : eeta.hom.IsOver (Spec (CommRingCat.of Kη)) := ⟨hReta⟩
  let eC (q : ℕ) := nativeSchemeIsoPullbackCohomologyEquiv Kη eeta MF MηFormal eM q
  exact ⟨eeta,hJeta,hReta,⟨eM⟩,fun q => ⟨eC q⟩,
    fun d => (eC (d+2)).toEquiv.subsingleton_congr.mpr (hHigher d)⟩

end
end BiranII.NativeFormalGenericCohomologyComparison
