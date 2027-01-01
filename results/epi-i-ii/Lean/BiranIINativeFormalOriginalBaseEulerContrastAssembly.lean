import BiranIIPhysicalChosenResidueAllCutoffEuler
import BiranIIOriginalSecondFormalGenericOriginalBaseEuler
import BiranIINativeChosenFormalAllDegreePair

/-! Genuine native two fibre comparison on the same chosen principal formal
trait, allowing nonzero higher cohomology. Actual original central and
generic Euler results are transported through actual ground-linear isos;
no cohomological vanishing or general proper-flat Euler theorem is assumed. -/
namespace BiranII.PhysicalChosenResidueOriginalBaseEulerContrast
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open BiranII.OriginalSecondRelativeReesPhysicalCut
open BiranII.NativeFormalChosenClosedCohomology BiranII.NativeFormalGenericAllDegreeComparison
open BiranII.NativeChosenFormalAllDegreePair BiranII.PhysicalChosenResidueAllCutoffEuler
open BiranII.OriginalSecondFormalGenericOriginalBaseEuler
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u w w'
variable (k : Type u) [Field k]
local notation "PS" => (PowerSeries k)
local notation "Kη" => (FractionRing PS)
local notation "c" => (Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff : PS →+* k)))
local notation "iη" => (Spec.map (CommRingCat.ofHom (algebraMap PS Kη)))
local notation "param" => (Spec.map (CommRingCat.ofHom
  (Polynomial.eval₂RingHom (PowerSeries.C : k →+* PS) PowerSeries.X)))

def NativeTwoFibreOriginalBaseEulerData
    {Xclosed Xeta Y : Scheme.{u}}
    (r0 : Xclosed ⟶ Spec (CommRingCat.of k))
    (reta : Xeta ⟶ Spec (CommRingCat.of Kη)) (π : Y ⟶ Spec (CommRingCat.of k))
    (M0 : Xclosed.Modules) (Mη : Xeta.Modules) (D₀ : Y.Modules)
    {ι : Type w} {Marks : ι → Type w'} (sH : Finset (Σ i, Marks i))
    (nH : (Σ i, Marks i) → ℕ) : Prop :=
  let _ : Xclosed.Over (Spec (CommRingCat.of k)) := ⟨r0⟩
  let _ : Xeta.Over (Spec (CommRingCat.of Kη)) := ⟨reta⟩
  let _ : Y.Over (Spec (CommRingCat.of k)) := ⟨π⟩
  (∀ q : ℕ, Module.Finite k (Cohomology M0 q)) ∧
  (∀ q : ℕ, Module.Finite Kη (Cohomology Mη q)) ∧
  ∀ N : ℕ,
    (∑ q ∈ Finset.range (N+2), (-1 : ℤ)^q * (Module.finrank k (Cohomology M0 q) : ℤ)) =
      (∑ q ∈ Finset.range (N+2), (-1 : ℤ)^q * (Module.finrank k (Cohomology D₀ q) : ℤ)) -
      (↑(∑ a ∈ sH, BiranII.tri (nH a)) : ℤ) ∧
    (∑ q ∈ Finset.range (N+2), (-1 : ℤ)^q * (Module.finrank Kη (Cohomology Mη q) : ℤ)) =
      (∑ q ∈ Finset.range (N+2), (-1 : ℤ)^q * (Module.finrank k (Cohomology D₀ q) : ℤ)) -
      (↑(∑ a ∈ sH, BiranII.tri (nH a)) : ℤ) ∧
    (∑ q ∈ Finset.range (N+2), (-1 : ℤ)^q * (Module.finrank k (Cohomology M0 q) : ℤ)) =
      (∑ q ∈ Finset.range (N+2), (-1 : ℤ)^q * (Module.finrank Kη (Cohomology Mη q) : ℤ))

def NativeFormalTwoFibreOriginalBaseEulerResult
    {G E Y : Scheme.{u}} (p : G ⟶ E) (l : Spec (CommRingCat.of PS) ⟶ E)
    (M : G.Modules) (π : Y ⟶ Spec (CommRingCat.of k)) (D₀ : Y.Modules)
    {ι : Type w} {Marks : ι → Type w'} (sH : Finset (Σ i, Marks i))
    (nH : (Σ i, Marks i) → ℕ) : Prop :=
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
  NativeTwoFibreOriginalBaseEulerData k r0 reta π M0 Mη D₀ sH nH

def NativeChosenCentralOriginalBaseEulerInput
    {G X E : Scheme.{u}} (b : G ⟶ X) (pE : X ⟶ E) (K : CommRingCat.{u})
    (sZero : Spec K ⟶ E) (cut : SecondPhysicalCut b (pullback.fst pE sZero))
    (α : K ⟶ CommRingCat.of k) (M : G.Modules)
    {Y : Scheme.{u}} (π : Y ⟶ Spec (CommRingCat.of k)) (D₀ : Y.Modules)
    {ι : Type w} {Marks : ι → Type w'} (sH : Finset (Σ i, Marks i))
    (nH : (Σ i, Marks i) → ℕ) : Prop :=
  let fZ := cut.toFirstZero ≫ pullback.snd pE sZero
  let a := pullback.fst fZ (Spec.map α)
  let rZ := pullback.snd fZ (Spec.map α)
  let Mcentral := (Scheme.Modules.pullback a).obj ((Scheme.Modules.pullback cut.toTotal).obj M)
  ChosenPhysicalAllCutoffEuler k rZ π Mcentral D₀ sH nH

def NativeIteratedFormalOriginalBaseEuler
    {G X E : Scheme.{u}} (b : G ⟶ X) (pE : X ⟶ E)
    (l : Spec (CommRingCat.of PS) ⟶ E) (M : G.Modules)
    {Y : Scheme.{u}} (π : Y ⟶ Spec (CommRingCat.of k)) (D₀ : Y.Modules)
    {ι : Type w} {Marks : ι → Type w'} (sH : Finset (Σ i, Marks i))
    (nH : (Σ i, Marks i) → ℕ) : Prop :=
  let feta := pullback.fst pE (iη ≫ l)
  let jF := pullback.fst b feta
  let rF := pullback.snd b feta ≫ pullback.snd pE (iη ≫ l)
  let MF := (Scheme.Modules.pullback jF).obj M
  FormalGenericOriginalBaseEuler k Kη π rF MF D₀ sH nH

def NativeChosenPrincipalOriginalBaseEulerContrastData
    (R : CommRingCat.{u}) (δ : R) (μ : Spec R ⟶ Spec (CommRingCat.of (Polynomial k)))
    {G X : Scheme.{u}} (b : G ⟶ X)
    (pE : X ⟶ Scheme.Opens.toScheme (X := Spec R) (PrimeSpectrum.basicOpen δ))
    (K : CommRingCat.{u}) (sZero : Spec K ⟶ Scheme.Opens.toScheme (X := Spec R) (PrimeSpectrum.basicOpen δ))
    (cut : SecondPhysicalCut b (pullback.fst pE sZero)) (α : K ⟶ CommRingCat.of k)
    (M : G.Modules) {Y : Scheme.{u}} (π : Y ⟶ Spec (CommRingCat.of k)) (D₀ : Y.Modules)
    {ι : Type w} {Marks : ι → Type w'} (sH : Finset (Σ i, Marks i))
    (nH : (Σ i, Marks i) → ℕ) : Prop :=
  let E : (Spec R).Opens := PrimeSpectrum.basicOpen δ
  ∃ l : Spec (CommRingCat.of PS) ⟶ E.toScheme,
    (l ≫ E.ι) ≫ μ = param ∧ c ≫ l = Spec.map α ≫ sZero ∧
    NativeChosenFormalAllDegreePairResult k b pE K sZero cut α l M ∧
    NativeFormalTwoFibreOriginalBaseEulerResult k (b ≫ pE) l M π D₀ sH nH

private theorem actual_native_two_fibre_original_base_euler_data
    {Z Xclosed Xeta Feta Y : Scheme.{u}}
    (rZ : Z ⟶ Spec (CommRingCat.of k)) (r0 : Xclosed ⟶ Spec (CommRingCat.of k))
    (reta : Xeta ⟶ Spec (CommRingCat.of Kη)) (rF : Feta ⟶ Spec (CommRingCat.of Kη))
    (π : Y ⟶ Spec (CommRingCat.of k))
    (Mcentral : Z.Modules) (M0 : Xclosed.Modules) (Mη : Xeta.Modules)
    (MF : Feta.Modules) (D₀ : Y.Modules)
    {ι : Type w} {Marks : ι → Type w'} (sH : Finset (Σ i, Marks i))
    (nH : (Σ i, Marks i) → ℕ)
    (hC : ChosenPhysicalAllCutoffEuler k rZ π Mcentral D₀ sH nH)
    (hF : FormalGenericOriginalBaseEuler k Kη π rF MF D₀ sH nH)
    (hIso0 : let _ : Z.Over (Spec (CommRingCat.of k)) := ⟨rZ⟩
      let _ : Xclosed.Over (Spec (CommRingCat.of k)) := ⟨r0⟩
      ∀ q : ℕ, Nonempty (Cohomology Mcentral q ≃ₗ[k] Cohomology M0 q))
    (hIsoη : let _ : Xeta.Over (Spec (CommRingCat.of Kη)) := ⟨reta⟩
      let _ : Feta.Over (Spec (CommRingCat.of Kη)) := ⟨rF⟩
      ∀ q : ℕ, Nonempty (Cohomology Mη q ≃ₗ[Kη] Cohomology MF q)) :
    NativeTwoFibreOriginalBaseEulerData k r0 reta π M0 Mη D₀ sH nH := by
  classical
  let _ : Z.Over (Spec (CommRingCat.of k)) := ⟨rZ⟩
  let _ : Y.Over (Spec (CommRingCat.of k)) := ⟨π⟩
  let _ : Xclosed.Over (Spec (CommRingCat.of k)) := ⟨r0⟩
  let _ : Xeta.Over (Spec (CommRingCat.of Kη)) := ⟨reta⟩
  let _ : Feta.Over (Spec (CommRingCat.of Kη)) := ⟨rF⟩
  let e0 (q : ℕ) : Cohomology Mcentral q ≃ₗ[k] Cohomology M0 q := (hIso0 q).some
  let eη (q : ℕ) : Cohomology Mη q ≃ₗ[Kη] Cohomology MF q := (hIsoη q).some
  have hFin0 (q : ℕ) : Module.Finite k (Cohomology M0 q) := by
    let _ : Module.Finite k (Cohomology Mcentral q) := hC.1 q
    exact Module.Finite.equiv (e0 q)
  have hFinη (q : ℕ) : Module.Finite Kη (Cohomology Mη q) := by
    let _ : Module.Finite Kη (Cohomology MF q) := hF.1 q
    exact Module.Finite.equiv (eη q).symm
  have hR0 (q : ℕ) : Module.finrank k (Cohomology M0 q) =
      Module.finrank k (Cohomology Mcentral q) := (e0 q).finrank_eq.symm
  have hRη (q : ℕ) : Module.finrank Kη (Cohomology Mη q) =
      Module.finrank Kη (Cohomology MF q) := (eη q).finrank_eq
  refine ⟨hFin0,hFinη,?_⟩
  intro N
  have hχ0 :
      (∑ q ∈ Finset.range (N+2), (-1 : ℤ)^q * (Module.finrank k (Cohomology M0 q) : ℤ)) =
        (∑ q ∈ Finset.range (N+2), (-1 : ℤ)^q * (Module.finrank k (Cohomology D₀ q) : ℤ)) -
        (↑(∑ a ∈ sH, BiranII.tri (nH a)) : ℤ) := by
    calc
      _ = (∑ q ∈ Finset.range (N+2), (-1 : ℤ)^q * (Module.finrank k (Cohomology Mcentral q) : ℤ)) := by
        apply Finset.sum_congr rfl
        intro q _hq
        rw [hR0 q]
      _ = _ := hC.2.2 N
  have hχη :
      (∑ q ∈ Finset.range (N+2), (-1 : ℤ)^q * (Module.finrank Kη (Cohomology Mη q) : ℤ)) =
        (∑ q ∈ Finset.range (N+2), (-1 : ℤ)^q * (Module.finrank k (Cohomology D₀ q) : ℤ)) -
        (↑(∑ a ∈ sH, BiranII.tri (nH a)) : ℤ) := by
    calc
      _ = (∑ q ∈ Finset.range (N+2), (-1 : ℤ)^q * (Module.finrank Kη (Cohomology MF q) : ℤ)) := by
        apply Finset.sum_congr rfl
        intro q _hq
        rw [hRη q]
      _ = _ := hF.2 N
  exact ⟨hχ0,hχη,hχ0.trans hχη.symm⟩

private theorem actual_native_formal_original_base_euler_same_l
    {G X E : Scheme.{u}} (b : G ⟶ X) (pE : X ⟶ E) (K : CommRingCat.{u})
    (sZero : Spec K ⟶ E) (cut : SecondPhysicalCut b (pullback.fst pE sZero))
    (α : K ⟶ CommRingCat.of k) (l : Spec (CommRingCat.of PS) ⟶ E) (M : G.Modules)
    {Y : Scheme.{u}} (π : Y ⟶ Spec (CommRingCat.of k)) (D₀ : Y.Modules)
    {ι : Type w} {Marks : ι → Type w'} (sH : Finset (Σ i, Marks i))
    (nH : (Σ i, Marks i) → ℕ)
    (hC : NativeChosenCentralOriginalBaseEulerInput k b pE K sZero cut α M π D₀ sH nH)
    (hP : NativeChosenFormalAllDegreePairResult k b pE K sZero cut α l M)
    (hGeneric : NativeIteratedFormalOriginalBaseEuler k b pE l M π D₀ sH nH) :
    NativeFormalTwoFibreOriginalBaseEulerResult k (b ≫ pE) l M π D₀ sH nH := by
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
  have hClosed : NativeFormalChosenClosedCohomologyResult k (b ≫ pE) l a cut.toTotal rZ M := hP.1
  obtain ⟨_hFlat,_hProper,_e0,_hJ0,_hR0,_hM0,hIso0⟩ := hClosed
  have hEta : NativeFormalGenericAllDegreeComparisonResult k b pE l M := hP.2
  obtain ⟨_eeta,_hJη,_hRη,_hMη,hIsoη⟩ := hEta
  exact actual_native_two_fibre_original_base_euler_data k rZ r0 reta rF π Mcentral M0 Mη MF D₀
    sH nH hC hGeneric hIso0 hIsoη

theorem actual_native_chosen_principal_original_base_euler_contrast
    (R : CommRingCat.{u}) (δ : R) (μ : Spec R ⟶ Spec (CommRingCat.of (Polynomial k)))
    {G X : Scheme.{u}} (b : G ⟶ X)
    (pE : X ⟶ Scheme.Opens.toScheme (X := Spec R) (PrimeSpectrum.basicOpen δ))
    (K : CommRingCat.{u}) (sZero : Spec K ⟶ Scheme.Opens.toScheme (X := Spec R) (PrimeSpectrum.basicOpen δ))
    (cut : SecondPhysicalCut b (pullback.fst pE sZero)) (α : K ⟶ CommRingCat.of k)
    (M : G.Modules) {Y : Scheme.{u}} (π : Y ⟶ Spec (CommRingCat.of k)) (D₀ : Y.Modules)
    {ι : Type w} {Marks : ι → Type w'} (sH : Finset (Σ i, Marks i))
    (nH : (Σ i, Marks i) → ℕ)
    (hC : NativeChosenCentralOriginalBaseEulerInput k b pE K sZero cut α M π D₀ sH nH)
    (hP : NativeChosenPrincipalFormalAllDegreePair k R δ μ b pE K sZero cut α M)
    (hGeneric : ∀ l : Spec (CommRingCat.of PS) ⟶
      Scheme.Opens.toScheme (X := Spec R) (PrimeSpectrum.basicOpen δ),
      (l ≫ (Scheme.Opens.ι (X := Spec R) (PrimeSpectrum.basicOpen δ))) ≫ μ = param →
      NativeIteratedFormalOriginalBaseEuler k b pE l M π D₀ sH nH) :
    NativeChosenPrincipalOriginalBaseEulerContrastData k R δ μ b pE K sZero cut α M π D₀ sH nH := by
  obtain ⟨l,hl,hResidue,hPair⟩ := hP
  exact ⟨l,hl,hResidue,hPair,
    actual_native_formal_original_base_euler_same_l k b pE K sZero cut α l M π D₀ sH nH
      hC hPair (hGeneric l hl)⟩

end
end BiranII.PhysicalChosenResidueOriginalBaseEulerContrast
