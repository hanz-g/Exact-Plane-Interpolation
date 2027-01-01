import BiranIIPhysicalChosenResidueFormalClosedEuler
import BiranIIOriginalSecondFormalGenericPlaneEuler
import BiranIIOriginalSelectedPlaneHomogeneousSections
import EPIPaperISexticOriginalVeroneseGradedCodimension

/-! Exact numerical equality of the closed and fraction fibres of the
SAME chosen original principal formal trait, in nonnegative degree
on the literal Fin3 base plane. Retain the witness l from the already
verified closed Euler package and its actual fraction/iterated
scheme-module cohomology comparison. The generic Euler calculation
holds for that very l. This is a direct comparison of the actual two
fibres by independent geometry, not a general proper-flat theorem. -/
namespace BiranII.PhysicalChosenResidueFormalEulerContrast
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open BiranII.OriginalSecondRelativeReesPhysicalCut
open BiranII.NativeChosenFormalPhysicalPair
open BiranII.NativeFormalGenericCohomologyComparison
open BiranII.PhysicalChosenResidueFormalClosedEuler
open BiranII.OriginalSecondFormalGenericPlaneEuler
open BiranII.OriginalSecondSelectedCentralFixedResiduePlaneSignedHOneDimension
open BiranII.OriginalSelectedPlaneHomogeneousSections
open EPIPaperI.CriticalProjectiveX0WeightFrame
open scoped AlgebraicGeometry BigOperators
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
noncomputable section
universe u w w'
variable (k : Type u) [Field k]
local notation "PS" => (PowerSeries k)
local notation "Kη" => (FractionRing PS)
local notation "iη" => (Spec.map (CommRingCat.ofHom (algebraMap PS Kη)))
local notation "c" => (Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff : PS →+* k)))
local notation "param" => (Spec.map (CommRingCat.ofHom
  (Polynomial.eval₂RingHom (PowerSeries.C : k →+* PS) PowerSeries.X)))

def NativeBasePlaneDegreeEuler {Y : Scheme.{u}}
    (π : Y ⟶ Spec (CommRingCat.of k)) (D₀ : Y.Modules) (n : ℕ) : Prop :=
  let _ : Y.Over (Spec (CommRingCat.of k)) := ⟨π⟩
  ∀ N : ℕ,
    (∑ q ∈ Finset.range (N+2), (-1 : ℤ)^q * (Module.finrank k (Cohomology D₀ q) : ℤ)) =
      (↑((n+2).choose 2) : ℤ)

theorem actual_native_nonnegative_plane_base_euler (n : ℕ) :
    NativeBasePlaneDegreeEuler k (signedPlaneProjection k) (signedPlaneLine k (n : ℤ)) n := by
  let _ : (signedPlaneScheme k).Over (Spec (CommRingCat.of k)) := ⟨signedPlaneProjection k⟩
  let D₀ := signedPlaneLine k (n : ℤ)
  let e := (actualOriginalFin3HomogeneousGroundSections k n).trans
    (cohomologyZeroBaseLinearEquiv k (signedPlaneScheme k) D₀).symm
  have h0 : Module.finrank k (Cohomology D₀ 0) = (n+2).choose 2 :=
    e.finrank_eq.symm.trans (EPIPaperISexticProj.literalPlaneGrade_finrank k n)
  let _ : Subsingleton (Cohomology D₀ 1) :=
    EPIShared.NativeOriginalSignedPlaneHOneZero.actual_original_signed_plane_HOne_zero k (n : ℤ)
  have h1 : Module.finrank k (Cohomology D₀ 1) = 0 := Module.finrank_zero_of_subsingleton
  have hHigher (d : ℕ) : Subsingleton (Cohomology D₀ (d+2)) :=
    EPIShared.NativeOriginalSignedPlaneHigherZero.actual_original_signed_plane_higher_zero k (n : ℤ)
      (by omega) d
  change ∀ N : ℕ,
    (∑ q ∈ Finset.range (N+2), (-1 : ℤ)^q * (Module.finrank k (Cohomology D₀ q) : ℤ)) =
      (↑((n+2).choose 2) : ℤ)
  intro N
  induction N with
  | zero => simp [Finset.sum_range_succ,h0,h1]
  | succ N ih =>
      let _ : Subsingleton (Cohomology D₀ (N+2)) := hHigher N
      have hz : Module.finrank k (Cohomology D₀ (N+2)) = 0 :=
        Module.finrank_zero_of_subsingleton
      change (∑ q ∈ Finset.range ((N+2)+1), (-1 : ℤ)^q *
        (Module.finrank k (Cohomology D₀ q) : ℤ)) = _
      rw [Finset.sum_range_succ,hz]
      simpa only [Int.natCast_zero,mul_zero,add_zero] using ih

def NativeIteratedFormalFullEuler
    {G X E : Scheme.{u}} (b : G ⟶ X) (pE : X ⟶ E)
    (l : Spec (CommRingCat.of PS) ⟶ E) (M : G.Modules)
    {ι : Type w} {Marks : ι → Type w'} (sH : Finset (Σ i, Marks i))
    (nH : (Σ i, Marks i) → ℕ) (n : ℕ) : Prop :=
  let feta := pullback.fst pE (iη ≫ l)
  let jF := pullback.fst b feta
  let rF := pullback.snd b feta ≫ pullback.snd pE (iη ≫ l)
  let MF := (Scheme.Modules.pullback jF).obj M
  FormalGenericPlaneEuler Kη rF MF sH nH n

def NativeTwoFibreEulerContrastData
    {Xclosed Xeta : Scheme.{u}}
    (r0 : Xclosed ⟶ Spec (CommRingCat.of k)) (reta : Xeta ⟶ Spec (CommRingCat.of Kη))
    (M0 : Xclosed.Modules) (Mη : Xeta.Modules)
    {ι : Type w} {Marks : ι → Type w'} (sH : Finset (Σ i, Marks i))
    (nH : (Σ i, Marks i) → ℕ) (n : ℕ) : Prop :=
  let _ : Xclosed.Over (Spec (CommRingCat.of k)) := ⟨r0⟩
  let _ : Xeta.Over (Spec (CommRingCat.of Kη)) := ⟨reta⟩
  (∀ q : ℕ, Module.Finite k (Cohomology M0 q)) ∧
    (∀ q : ℕ, Module.Finite Kη (Cohomology Mη q)) ∧
    (∀ d : ℕ, Subsingleton (Cohomology M0 (d+2))) ∧
    (∀ d : ℕ, Subsingleton (Cohomology Mη (d+2))) ∧
    ∀ N : ℕ,
      (∑ q ∈ Finset.range (N+2), (-1 : ℤ)^q * (Module.finrank k (Cohomology M0 q) : ℤ)) =
        (↑((n+2).choose 2) : ℤ) - (↑(∑ a ∈ sH, BiranII.tri (nH a)) : ℤ) ∧
      (∑ q ∈ Finset.range (N+2), (-1 : ℤ)^q * (Module.finrank Kη (Cohomology Mη q) : ℤ)) =
        (↑((n+2).choose 2) : ℤ) - (↑(∑ a ∈ sH, BiranII.tri (nH a)) : ℤ) ∧
      (∑ q ∈ Finset.range (N+2), (-1 : ℤ)^q * (Module.finrank k (Cohomology M0 q) : ℤ)) =
        (∑ q ∈ Finset.range (N+2), (-1 : ℤ)^q * (Module.finrank Kη (Cohomology Mη q) : ℤ))

def NativeFormalClosedFractionEulerContrast
    {G E : Scheme.{u}} (p : G ⟶ E) (l : Spec (CommRingCat.of PS) ⟶ E)
    (M : G.Modules) {ι : Type w} {Marks : ι → Type w'} (sH : Finset (Σ i, Marks i))
    (nH : (Σ i, Marks i) → ℕ) (n : ℕ) : Prop :=
  let jA := pullback.fst p l
  let pA := pullback.snd p l
  let MA := (Scheme.Modules.pullback jA).obj M
  let _Xclosed := pullback pA c
  let i0 := pullback.fst pA c
  let r0 := pullback.snd pA c
  let M0 := (Scheme.Modules.pullback i0).obj MA
  let _Xeta := pullback pA iη
  let jeta := pullback.fst pA iη
  let reta := pullback.snd pA iη
  let Mη := (Scheme.Modules.pullback jeta).obj MA
  NativeTwoFibreEulerContrastData k r0 reta M0 Mη sH nH n

private theorem actual_native_two_fibre_euler_contrast_data
    {Z Xclosed Xeta Feta Y : Scheme.{u}}
    (rZ : Z ⟶ Spec (CommRingCat.of k)) (r0 : Xclosed ⟶ Spec (CommRingCat.of k))
    (reta : Xeta ⟶ Spec (CommRingCat.of Kη)) (rF : Feta ⟶ Spec (CommRingCat.of Kη))
    (π : Y ⟶ Spec (CommRingCat.of k))
    (Mcentral : Z.Modules) (M0 : Xclosed.Modules) (Mη : Xeta.Modules)
    (MF : Feta.Modules) (D₀ : Y.Modules)
    {ι : Type w} {Marks : ι → Type w'} (sH : Finset (Σ i, Marks i))
    (nH : (Σ i, Marks i) → ℕ) (n : ℕ)
    (hBase : NativeBasePlaneDegreeEuler k π D₀ n)
    (h0 : NativeFormalClosedEulerData k rZ r0 π Mcentral M0 D₀ sH nH)
    (hF : FormalGenericPlaneEuler Kη rF MF sH nH n)
    (hC : let _ : Xeta.Over (Spec (CommRingCat.of Kη)) := ⟨reta⟩
      let _ : Feta.Over (Spec (CommRingCat.of Kη)) := ⟨rF⟩
      ∀ q : ℕ, Nonempty (Cohomology Mη q ≃ₗ[Kη] Cohomology MF q))
    (hHigherEta : ∀ d : ℕ, Subsingleton (Cohomology Mη (d+2))) :
    NativeTwoFibreEulerContrastData k r0 reta M0 Mη sH nH n := by
  classical
  let _ : Z.Over (Spec (CommRingCat.of k)) := ⟨rZ⟩
  let _ : Y.Over (Spec (CommRingCat.of k)) := ⟨π⟩
  let _ : Xclosed.Over (Spec (CommRingCat.of k)) := ⟨r0⟩
  let _ : Xeta.Over (Spec (CommRingCat.of Kη)) := ⟨reta⟩
  let _ : Feta.Over (Spec (CommRingCat.of Kη)) := ⟨rF⟩
  let e (q : ℕ) : Cohomology Mη q ≃ₗ[Kη] Cohomology MF q := (hC q).some
  have hFinη (q : ℕ) : Module.Finite Kη (Cohomology Mη q) := by
    let _ : Module.Finite Kη (Cohomology MF q) := hF.1 q
    exact Module.Finite.equiv (e q).symm
  have hR (q : ℕ) : Module.finrank Kη (Cohomology Mη q) =
      Module.finrank Kη (Cohomology MF q) := (e q).finrank_eq
  refine ⟨h0.1,hFinη,h0.2.1,hHigherEta,?_⟩
  intro N
  have hχ0 :
      (∑ q ∈ Finset.range (N+2), (-1 : ℤ)^q * (Module.finrank k (Cohomology M0 q) : ℤ)) =
        (↑((n+2).choose 2) : ℤ) - (↑(∑ a ∈ sH, BiranII.tri (nH a)) : ℤ) := by
    rw [h0.2.2.2 N,hBase N]
  have hχη :
      (∑ q ∈ Finset.range (N+2), (-1 : ℤ)^q * (Module.finrank Kη (Cohomology Mη q) : ℤ)) =
        (↑((n+2).choose 2) : ℤ) - (↑(∑ a ∈ sH, BiranII.tri (nH a)) : ℤ) := by
    calc
      _ = (∑ q ∈ Finset.range (N+2), (-1 : ℤ)^q * (Module.finrank Kη (Cohomology MF q) : ℤ)) := by
        apply Finset.sum_congr rfl
        intro q _hq
        rw [hR q]
      _ = _ := hF.2.2 N
  exact ⟨hχ0,hχη,hχ0.trans hχη.symm⟩


private theorem actual_native_formal_euler_contrast_same_l
    {G X E : Scheme.{u}} (b : G ⟶ X) (pE : X ⟶ E) (K : CommRingCat.{u})
    (sZero : Spec K ⟶ E) (cut : SecondPhysicalCut b (pullback.fst pE sZero))
    (α : K ⟶ CommRingCat.of k) (l : Spec (CommRingCat.of PS) ⟶ E) (M : G.Modules)
    {Y : Scheme.{u}} (π : Y ⟶ Spec (CommRingCat.of k)) (D₀ : Y.Modules)
    {ι : Type w} {Marks : ι → Type w'} (sH : Finset (Σ i, Marks i))
    (nH : (Σ i, Marks i) → ℕ) (n : ℕ)
    (hBase : NativeBasePlaneDegreeEuler k π D₀ n)
    (hP : NativeChosenFormalHigherPair k b pE K sZero cut α l M)
    (hClosed : NativeChosenFormalClosedEulerResult k b pE K sZero cut α l M π D₀ sH nH)
    (hGeneric : NativeIteratedFormalFullEuler k b pE l M sH nH n) :
    NativeFormalClosedFractionEulerContrast k (b ≫ pE) l M sH nH n := by
  let fZ := cut.toFirstZero ≫ pullback.snd pE sZero
  let a := pullback.fst fZ (Spec.map α)
  let rZ := pullback.snd fZ (Spec.map α)
  let Mcentral := (Scheme.Modules.pullback a).obj ((Scheme.Modules.pullback cut.toTotal).obj M)
  let jA := pullback.fst (b ≫ pE) l
  let pA := pullback.snd (b ≫ pE) l
  let MA := (Scheme.Modules.pullback jA).obj M
  let i0 := pullback.fst pA c
  let r0 := pullback.snd pA c
  let M0 := (Scheme.Modules.pullback i0).obj MA
  let jeta := pullback.fst pA iη
  let reta := pullback.snd pA iη
  let Mη := (Scheme.Modules.pullback jeta).obj MA
  let feta := pullback.fst pE (iη ≫ l)
  let jF := pullback.fst b feta
  let rF := pullback.snd b feta ≫ pullback.snd pE (iη ≫ l)
  let MF := (Scheme.Modules.pullback jF).obj M
  have h0 : NativeFormalClosedEulerData k rZ r0 π Mcentral M0 D₀ sH nH := hClosed
  have hF : FormalGenericPlaneEuler Kη rF MF sH nH n := hGeneric
  have hIso : NativeFormalGenericCohomologyComparisonResult k b pE l M := hP.2
  obtain ⟨_eeta,_hJ,_hR,_hM,hC,hHigherEta⟩ := hIso
  exact actual_native_two_fibre_euler_contrast_data k rZ r0 reta rF π Mcentral M0 Mη MF D₀
    sH nH n hBase h0 hF hC hHigherEta

def NativeChosenPrincipalFormalEulerContrast
    (R : CommRingCat.{u}) (δ : R) (μ : Spec R ⟶ Spec (CommRingCat.of (Polynomial k)))
    {G X : Scheme.{u}} (b : G ⟶ X)
    (pE : X ⟶ Scheme.Opens.toScheme (X := Spec R) (PrimeSpectrum.basicOpen δ))
    (K : CommRingCat.{u}) (sZero : Spec K ⟶ Scheme.Opens.toScheme (X := Spec R) (PrimeSpectrum.basicOpen δ))
    (cut : SecondPhysicalCut b (pullback.fst pE sZero)) (α : K ⟶ CommRingCat.of k)
    (M : G.Modules) {Y : Scheme.{u}} (π : Y ⟶ Spec (CommRingCat.of k)) (D₀ : Y.Modules)
    {ι : Type w} {Marks : ι → Type w'} (sH : Finset (Σ i, Marks i))
    (nH : (Σ i, Marks i) → ℕ) (n : ℕ) : Prop :=
  let E : (Spec R).Opens := PrimeSpectrum.basicOpen δ
  ∃ l : Spec (CommRingCat.of PS) ⟶ E.toScheme,
    (l ≫ E.ι) ≫ μ = param ∧ c ≫ l = Spec.map α ≫ sZero ∧
    NativeChosenFormalHigherPair k b pE K sZero cut α l M ∧
    NativeChosenFormalClosedEulerResult k b pE K sZero cut α l M π D₀ sH nH ∧
    NativeFormalClosedFractionEulerContrast k (b ≫ pE) l M sH nH n

theorem actual_native_chosen_principal_formal_euler_contrast
    (R : CommRingCat.{u}) (δ : R) (μ : Spec R ⟶ Spec (CommRingCat.of (Polynomial k)))
    {G X : Scheme.{u}} (b : G ⟶ X)
    (pE : X ⟶ Scheme.Opens.toScheme (X := Spec R) (PrimeSpectrum.basicOpen δ))
    (K : CommRingCat.{u}) (sZero : Spec K ⟶ Scheme.Opens.toScheme (X := Spec R) (PrimeSpectrum.basicOpen δ))
    (cut : SecondPhysicalCut b (pullback.fst pE sZero)) (α : K ⟶ CommRingCat.of k)
    (M : G.Modules) {Y : Scheme.{u}} (π : Y ⟶ Spec (CommRingCat.of k)) (D₀ : Y.Modules)
    {ι : Type w} {Marks : ι → Type w'} (sH : Finset (Σ i, Marks i))
    (nH : (Σ i, Marks i) → ℕ) (n : ℕ)
    (hBase : NativeBasePlaneDegreeEuler k π D₀ n)
    (hClosed : NativeChosenPrincipalFormalClosedEulerResult k R δ μ b pE K sZero cut α M π D₀ sH nH)
    (hGeneric : ∀ l : Spec (CommRingCat.of PS) ⟶
      Scheme.Opens.toScheme (X := Spec R) (PrimeSpectrum.basicOpen δ),
      (l ≫ (Scheme.Opens.ι (X := Spec R) (PrimeSpectrum.basicOpen δ))) ≫ μ = param →
      NativeIteratedFormalFullEuler k b pE l M sH nH n) :
    NativeChosenPrincipalFormalEulerContrast k R δ μ b pE K sZero cut α M π D₀ sH nH n := by
  obtain ⟨l,hl,hResidue,hP,hC⟩ := hClosed
  exact ⟨l,hl,hResidue,hP,hC,
    actual_native_formal_euler_contrast_same_l k b pE K sZero cut α l M π D₀ sH nH n
      hBase hP hC (hGeneric l hl)⟩

end

end BiranII.PhysicalChosenResidueFormalEulerContrast
