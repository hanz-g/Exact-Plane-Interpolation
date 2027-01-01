import BiranIINativeSchemeIsoPullbackCohomology
import BiranIINativeIteratedScalarPullbackSections
import BiranIINativeFormalGenericGroundSections
import BiranIINativeFormalSelectedPhysicalCutUpper
import BiranIIOriginalPrincipalFormalBranchSameResidue
import BiranIINativeFormalChosenClosedCohomology

/-! Genuine fraction fibre of the actual formal trait compared to the
actual iterated marked pullback of b over the same base E. Retain the
two actual arrows, actual module iso and all-degree ground cohomology;
no hypothesis on higher cohomology, and no asserted vanishing. -/
namespace BiranII.NativeFormalGenericAllDegreeComparison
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

def NativeFormalGenericAllDegreeComparisonResult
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
      ∀ q : ℕ, Nonempty (Cohomology MηFormal q ≃ₗ[Kη] Cohomology MF q)

theorem actual_native_formal_generic_all_degree_comparison
    {G X E : Scheme.{u}} (b : G ⟶ X) (pE : X ⟶ E)
    (l : Spec (CommRingCat.of PS) ⟶ E) (M : G.Modules) :
    NativeFormalGenericAllDegreeComparisonResult k b pE l M := by
  unfold NativeFormalGenericAllDegreeComparisonResult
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
  exact ⟨eeta,hJeta,hReta,⟨eM⟩,fun q => ⟨eC q⟩⟩

end
end BiranII.NativeFormalGenericAllDegreeComparison

/-! Native same selected physical cut and same formal principal branch.
The actual closed line is the chosen central line, and the actual
generic line of the formal trait is the iterated marked generic line.
The two actual cohomology comparisons are retained as a semantic pair.
The independent literal reassembles all exact original fields and quantifiers.
No semicontinuity or Euler constancy is assumed or asserted. -/
namespace BiranII.NativeChosenFormalAllDegreePair
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open BiranII.OriginalSecondRelativeReesPhysicalCut BiranII.NativeFormalSelectedPhysicalCutUpper
open BiranII.FormalBaseChangeSameSelectedFibre BiranII.NativeSchemeIsoPullbackCohomology
open BiranII.OriginalPrincipalFormalBranchSameResidue
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable (k : Type u) [Field k]
local notation "PS" => (PowerSeries k)
local notation "Kη" => (FractionRing PS)
local notation "c" => (Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff : PS →+* k)))
local notation "iη" => (Spec.map (CommRingCat.ofHom (algebraMap PS Kη)))
local notation "param" => (Spec.map (CommRingCat.ofHom
  (Polynomial.eval₂RingHom (PowerSeries.C : k →+* PS) PowerSeries.X)))

def NativeChosenFormalAllDegreePairResult
    {G X E : Scheme.{u}} (b : G ⟶ X) (pE : X ⟶ E) (K : CommRingCat.{u})
    (sZero : Spec K ⟶ E) (cut : SecondPhysicalCut b (pullback.fst pE sZero))
    (α : K ⟶ CommRingCat.of k) (l : Spec (CommRingCat.of PS) ⟶ E)
    (M : G.Modules) : Prop :=
    let fZ := cut.toFirstZero ≫ pullback.snd pE sZero
    let a := pullback.fst fZ (Spec.map α)
    let rZ := pullback.snd fZ (Spec.map α)
    BiranII.NativeFormalChosenClosedCohomology.NativeFormalChosenClosedCohomologyResult
      k (b ≫ pE) l a cut.toTotal rZ M ∧
    BiranII.NativeFormalGenericAllDegreeComparison.NativeFormalGenericAllDegreeComparisonResult
      k b pE l M


theorem actual_native_chosen_formal_all_degree_pair
    {G X E : Scheme.{u}} (b : G ⟶ X) (pE : X ⟶ E) (K : CommRingCat.{u})
    (sZero : Spec K ⟶ E) (cut : SecondPhysicalCut b (pullback.fst pE sZero))
    (α : K ⟶ CommRingCat.of k) (l : Spec (CommRingCat.of PS) ⟶ E)
    (M : G.Modules)
    (hl : c ≫ l = Spec.map α ≫ sZero)
    (hFlat : Flat (b ≫ pE)) (hProper : IsProper (b ≫ pE)) :
    NativeChosenFormalAllDegreePairResult k b pE K sZero cut α l M := by
  unfold NativeChosenFormalAllDegreePairResult
  intro fZ a rZ
  have hZ : IsPullback (a ≫ cut.toTotal) rZ (b ≫ pE) (Spec.map α ≫ sZero) :=
    actual_native_selected_physical_cut_cartesian k b pE K sZero cut α
  exact ⟨BiranII.NativeFormalChosenClosedCohomology.actual_native_formal_chosen_closed_cohomology
      k (b ≫ pE) l a cut.toTotal rZ M (Spec.map α ≫ sZero) hl hZ hFlat hProper,
    BiranII.NativeFormalGenericAllDegreeComparison.actual_native_formal_generic_all_degree_comparison
      k b pE l M⟩


def NativeChosenPrincipalFormalAllDegreePair
    (R : CommRingCat.{u}) (δ : R) (μ : Spec R ⟶ Spec (CommRingCat.of (Polynomial k)))
    {G X : Scheme.{u}} (b : G ⟶ X)
    (pE : X ⟶ (Scheme.Opens.toScheme (X := Spec R) (PrimeSpectrum.basicOpen δ))) (K : CommRingCat.{u})
    (sZero : Spec K ⟶ (Scheme.Opens.toScheme (X := Spec R) (PrimeSpectrum.basicOpen δ)))
    (cut : SecondPhysicalCut b (pullback.fst pE sZero)) (α : K ⟶ CommRingCat.of k)
    (M : G.Modules) : Prop :=
    let E : (Spec R).Opens := PrimeSpectrum.basicOpen δ
    ∃ l : Spec (CommRingCat.of PS) ⟶ E.toScheme,
      (l ≫ E.ι) ≫ μ = param ∧ c ≫ l = Spec.map α ≫ sZero ∧
      NativeChosenFormalAllDegreePairResult k b pE K sZero cut α l M


theorem actual_native_chosen_principal_formal_all_degree_pair
    (R : CommRingCat.{u}) (δ : R) (μ : Spec R ⟶ Spec (CommRingCat.of (Polynomial k)))
    {G X : Scheme.{u}} (b : G ⟶ X)
    (pE : X ⟶ (Scheme.Opens.toScheme (X := Spec R) (PrimeSpectrum.basicOpen δ))) (K : CommRingCat.{u})
    (sZero : Spec K ⟶ (Scheme.Opens.toScheme (X := Spec R) (PrimeSpectrum.basicOpen δ)))
    (cut : SecondPhysicalCut b (pullback.fst pE sZero)) (α : K ⟶ CommRingCat.of k)
    (M : G.Modules)
    (β : CommRingCat.of (Polynomial k) ⟶ R) (r : R ⟶ CommRingCat.of k)
    (hEt : Etale (Spec.map β))
    (hr : β ≫ r = CommRingCat.ofHom (Polynomial.evalRingHom (0 : k)))
    (hδ : r.hom δ ≠ 0) (hRead : Spec.map β = μ)
    (hPoint : Spec.map α ≫ sZero ≫ (Scheme.Opens.ι (X := Spec R) (PrimeSpectrum.basicOpen δ)) = Spec.map r)
    (hFlat : Flat (b ≫ pE)) (hProper : IsProper (b ≫ pE)) :
    NativeChosenPrincipalFormalAllDegreePair k R δ μ b pE K sZero cut α M := by
  obtain ⟨_g,l,_hl,_hg,_hgr,hResidue,hParameter⟩ :=
    actual_original_principal_formal_branch_same_selected_residue k R β r hEt hr δ hδ K sZero α hPoint
  have hl : (l ≫ (Scheme.Opens.ι (X := Spec R) (PrimeSpectrum.basicOpen δ))) ≫ μ = param :=
    (congrArg (fun q => (l ≫ (Scheme.Opens.ι (X := Spec R) (PrimeSpectrum.basicOpen δ))) ≫ q) hRead).symm.trans hParameter
  exact ⟨l,hl,hResidue,
    actual_native_chosen_formal_all_degree_pair k b pE K sZero cut α l M
      hResidue hFlat hProper⟩

end
end BiranII.NativeChosenFormalAllDegreePair
