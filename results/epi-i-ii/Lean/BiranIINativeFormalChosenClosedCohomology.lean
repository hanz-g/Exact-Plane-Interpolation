import BiranIIFormalBaseChangeSameSelectedFibre
import BiranIINativeSchemeIsoPullbackCohomology

/-! Literal actual closed fibre of the same actual formal family:
the original central line is a double pullback along a,b.
The specified Cartesian residue gives the actual closed scheme iso,
both arrows, actual pulled module comparison and all-degree ground
cohomology. The original physical cut supplies precisely hZ. -/
namespace BiranII.NativeFormalChosenClosedCohomology
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open BiranII.FormalBaseChangeSameSelectedFibre BiranII.NativeSchemeIsoPullbackCohomology
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable (k : Type u) [Field k]
local notation "PS" => (PowerSeries k)
local notation "c" => (Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff : PS →+* k)))

private def actual_two_pullback_lines_along_iso
    {G W X Z Y : Scheme.{u}} (a : Z ⟶ W) (b : W ⟶ G)
    (i : Y ⟶ X) (j : X ⟶ G)
    (e : Z ≅ Y) (hJ : e.hom ≫ (i ≫ j) = a ≫ b) (M : G.Modules) :
    (Scheme.Modules.pullback a).obj ((Scheme.Modules.pullback b).obj M) ≅
      (Scheme.Modules.pullback e.hom).obj ((Scheme.Modules.pullback i).obj ((Scheme.Modules.pullback j).obj M)) :=
  (pullbackComp a b).app M ≪≫ (pullbackCongr hJ.symm).app M ≪≫
    ((pullbackComp e.hom (i ≫ j)).app M).symm ≪≫
    (Scheme.Modules.pullback e.hom).mapIso (((pullbackComp i j).app M).symm)

def NativeFormalChosenClosedCohomologyResult
    {G E Z W : Scheme.{u}} (p : G ⟶ E)
    (l : Spec (CommRingCat.of PS) ⟶ E)
    (a : Z ⟶ W) (b : W ⟶ G) (r : Z ⟶ Spec (CommRingCat.of k))
    (M : G.Modules) : Prop :=
    let jA := pullback.fst p l
    let pA := pullback.snd p l
    let MA := (Scheme.Modules.pullback jA).obj M
    let Xclosed := pullback pA c
    let i0 := pullback.fst pA c
    let r0 := pullback.snd pA c
    let M0 := (Scheme.Modules.pullback i0).obj MA
    let Mcentral := (Scheme.Modules.pullback a).obj ((Scheme.Modules.pullback b).obj M)
    let _ : Z.Over (Spec (CommRingCat.of k)) := ⟨r⟩
    let _ : Xclosed.Over (Spec (CommRingCat.of k)) := ⟨r0⟩
    Flat pA ∧ IsProper pA ∧
      ∃ e0 : Z ≅ Xclosed,
        e0.hom ≫ i0 ≫ jA = a ≫ b ∧ e0.hom ≫ r0 = r ∧
        Nonempty (Mcentral ≅ (Scheme.Modules.pullback e0.hom).obj M0) ∧
        ∀ q : ℕ, Nonempty (Cohomology Mcentral q ≃ₗ[k] Cohomology M0 q)

theorem actual_native_formal_chosen_closed_cohomology
    {G E Z W : Scheme.{u}} (p : G ⟶ E)
    (l : Spec (CommRingCat.of PS) ⟶ E)
    (a : Z ⟶ W) (b : W ⟶ G) (r : Z ⟶ Spec (CommRingCat.of k))
    (M : G.Modules)
    (s : Spec (CommRingCat.of k) ⟶ E) (hl : c ≫ l = s)
    (hZ : IsPullback (a ≫ b) r p s)
    (hFlat : Flat p) (hProper : IsProper p) :
    NativeFormalChosenClosedCohomologyResult k p l a b r M := by
  unfold NativeFormalChosenClosedCohomologyResult
  intro jA pA MA Xclosed i0 r0 M0 Mcentral overZ over0
  let _ : Z.Over (Spec (CommRingCat.of k)) := overZ
  let _ : Xclosed.Over (Spec (CommRingCat.of k)) := over0
  let _ : Flat p := hFlat
  let _ : IsProper p := hProper
  obtain ⟨hFlatA,hProperA,e0,hJ0,hR0,_rest⟩ :=
    actual_formal_basechange_same_selected_closed_fibre k p l s hl (a ≫ b) r hZ M
  have hJ0' : e0.hom ≫ (i0 ≫ jA) = a ≫ b := hJ0
  let eM0 : Mcentral ≅ (Scheme.Modules.pullback e0.hom).obj M0 :=
    actual_two_pullback_lines_along_iso a b i0 jA e0 hJ0' M
  let _ : e0.hom.IsOver (Spec (CommRingCat.of k)) := ⟨hR0⟩
  exact ⟨hFlatA,hProperA,e0,hJ0,hR0,⟨eM0⟩,
    fun q => ⟨nativeSchemeIsoPullbackCohomologyEquiv k e0 M0 Mcentral eM0 q⟩⟩

end
end BiranII.NativeFormalChosenClosedCohomology
