import BiranIINativeFormalSelectedPhysicalCutUpper
import BiranIIOriginalPrincipalFormalBranchSameResidue
import BiranIINativeFormalChosenClosedCohomology
import BiranIINativeFormalGenericCohomologyComparison
/-! Native same selected physical cut and same formal principal branch.
The actual closed line is the chosen central line, and the actual
generic line of the formal trait is the iterated marked generic line.
The two actual cohomology comparisons are retained as a semantic pair.
The independent literal reassembles all exact original fields and quantifiers.
No semicontinuity or Euler constancy is assumed or asserted. -/
namespace BiranII.NativeChosenFormalPhysicalPair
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

def NativeIteratedFormalHigherZero
    {G X E : Scheme.{u}} (b : G ⟶ X) (pE : X ⟶ E)
    (l : Spec (CommRingCat.of PS) ⟶ E) (M : G.Modules) : Prop :=
    let Feta := pullback b (pullback.fst pE (iη ≫ l))
    let jF : Feta ⟶ G := pullback.fst b (pullback.fst pE (iη ≫ l))
    ∀ d : ℕ, Subsingleton (Cohomology ((Scheme.Modules.pullback jF).obj M) (d+2))

def NativeChosenFormalHigherPair
    {G X E : Scheme.{u}} (b : G ⟶ X) (pE : X ⟶ E) (K : CommRingCat.{u})
    (sZero : Spec K ⟶ E) (cut : SecondPhysicalCut b (pullback.fst pE sZero))
    (α : K ⟶ CommRingCat.of k) (l : Spec (CommRingCat.of PS) ⟶ E)
    (M : G.Modules) : Prop :=
    let fZ := cut.toFirstZero ≫ pullback.snd pE sZero
    let a := pullback.fst fZ (Spec.map α)
    let rZ := pullback.snd fZ (Spec.map α)
    BiranII.NativeFormalChosenClosedCohomology.NativeFormalChosenClosedCohomologyResult
      k (b ≫ pE) l a cut.toTotal rZ M ∧
    BiranII.NativeFormalGenericCohomologyComparison.NativeFormalGenericCohomologyComparisonResult
      k b pE l M


theorem actual_native_chosen_formal_higher_pair
    {G X E : Scheme.{u}} (b : G ⟶ X) (pE : X ⟶ E) (K : CommRingCat.{u})
    (sZero : Spec K ⟶ E) (cut : SecondPhysicalCut b (pullback.fst pE sZero))
    (α : K ⟶ CommRingCat.of k) (l : Spec (CommRingCat.of PS) ⟶ E)
    (M : G.Modules)
    (hl : c ≫ l = Spec.map α ≫ sZero)
    (hFlat : Flat (b ≫ pE)) (hProper : IsProper (b ≫ pE))
    (hHigher : NativeIteratedFormalHigherZero k b pE l M) :
    NativeChosenFormalHigherPair k b pE K sZero cut α l M := by
  unfold NativeChosenFormalHigherPair
  intro fZ a rZ
  have hZ : IsPullback (a ≫ cut.toTotal) rZ (b ≫ pE) (Spec.map α ≫ sZero) :=
    actual_native_selected_physical_cut_cartesian k b pE K sZero cut α
  exact ⟨BiranII.NativeFormalChosenClosedCohomology.actual_native_formal_chosen_closed_cohomology
      k (b ≫ pE) l a cut.toTotal rZ M (Spec.map α ≫ sZero) hl hZ hFlat hProper,
    BiranII.NativeFormalGenericCohomologyComparison.actual_native_formal_generic_cohomology_comparison
      k b pE l M hHigher⟩


def NativeChosenPrincipalFormalHigherPair
    (R : CommRingCat.{u}) (δ : R) (μ : Spec R ⟶ Spec (CommRingCat.of (Polynomial k)))
    {G X : Scheme.{u}} (b : G ⟶ X)
    (pE : X ⟶ (Scheme.Opens.toScheme (X := Spec R) (PrimeSpectrum.basicOpen δ))) (K : CommRingCat.{u})
    (sZero : Spec K ⟶ (Scheme.Opens.toScheme (X := Spec R) (PrimeSpectrum.basicOpen δ)))
    (cut : SecondPhysicalCut b (pullback.fst pE sZero)) (α : K ⟶ CommRingCat.of k)
    (M : G.Modules) : Prop :=
    let E : (Spec R).Opens := PrimeSpectrum.basicOpen δ
    ∃ l : Spec (CommRingCat.of PS) ⟶ E.toScheme,
      (l ≫ E.ι) ≫ μ = param ∧ c ≫ l = Spec.map α ≫ sZero ∧
      NativeChosenFormalHigherPair k b pE K sZero cut α l M


theorem actual_native_chosen_principal_formal_higher_pair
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
    (hFlat : Flat (b ≫ pE)) (hProper : IsProper (b ≫ pE))
    (hGeneric : ∀ (l : Spec (CommRingCat.of PS) ⟶ (Scheme.Opens.toScheme (X := Spec R) (PrimeSpectrum.basicOpen δ))),
      (l ≫ (Scheme.Opens.ι (X := Spec R) (PrimeSpectrum.basicOpen δ))) ≫ μ = param →
      NativeIteratedFormalHigherZero k b pE l M) :
    NativeChosenPrincipalFormalHigherPair k R δ μ b pE K sZero cut α M := by
  obtain ⟨_g,l,_hl,_hg,_hgr,hResidue,hParameter⟩ :=
    actual_original_principal_formal_branch_same_selected_residue k R β r hEt hr δ hδ K sZero α hPoint
  have hl : (l ≫ (Scheme.Opens.ι (X := Spec R) (PrimeSpectrum.basicOpen δ))) ≫ μ = param :=
    (congrArg (fun q => (l ≫ (Scheme.Opens.ι (X := Spec R) (PrimeSpectrum.basicOpen δ))) ≫ q) hRead).symm.trans hParameter
  exact ⟨l,hl,hResidue,
    actual_native_chosen_formal_higher_pair k b pE K sZero cut α l M
      hResidue hFlat hProper (hGeneric l hl)⟩

end
end BiranII.NativeChosenFormalPhysicalPair
