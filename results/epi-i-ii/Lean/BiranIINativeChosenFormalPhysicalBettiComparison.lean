import BiranIINativeChosenFormalPhysicalPair
import BiranIIPhysicalChosenResidueFormalTotalAllFinite
import BiranIINativeChosenFormalLiteralBettiComparison

/-! The precise original chosen alpha and l: transfer the native all-prime
fibre specialization to the actual central physical cut and actual
iterated fraction fibre, with their same pulled-back weighted lines.
No different branch is chosen. This is not an abstract rank-min theorem. -/
namespace BiranII.NativeChosenFormalPhysicalBettiComparison
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open BiranII.OriginalSecondRelativeReesPhysicalCut
open BiranII.NativeChosenFormalPhysicalPair
open BiranII.PhysicalChosenResidueFormalTotalAllFinite
open BiranII.NativeChosenFormalLiteralBettiComparison
open BiranII.NativeFormalChosenClosedCohomology BiranII.NativeFormalGenericCohomologyComparison
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable (k : Type u) [Field k]
local notation "PS" => (PowerSeries k)
local notation "Kη" => (FractionRing PS)
local notation "c" => (Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff : PS →+* k)))
local notation "iη" => (Spec.map (CommRingCat.ofHom (algebraMap PS Kη)))

def NativeChosenPhysicalBettiComparison
    {G X E : Scheme.{u}} (b : G ⟶ X) (pE : X ⟶ E) (K : CommRingCat.{u})
    (sZero : Spec K ⟶ E) (cut : SecondPhysicalCut b (Limits.pullback.fst pE sZero))
    (α : K ⟶ CommRingCat.of k) (l : Spec (CommRingCat.of PS) ⟶ E)
    (M : G.Modules) : Prop :=
  let fZ := cut.toFirstZero ≫ Limits.pullback.snd pE sZero
  let Z := Limits.pullback fZ (Spec.map α)
  let a := Limits.pullback.fst fZ (Spec.map α)
  let rZ := Limits.pullback.snd fZ (Spec.map α)
  let Mcentral := (Scheme.Modules.pullback a).obj ((Scheme.Modules.pullback cut.toTotal).obj M)
  let feta := Limits.pullback.fst pE (iη ≫ l)
  let Feta := Limits.pullback b feta
  let jF := Limits.pullback.fst b feta
  let rF := Limits.pullback.snd b feta ≫ Limits.pullback.snd pE (iη ≫ l)
  let MF := (Scheme.Modules.pullback jF).obj M
  let _ : Z.Over (Spec (CommRingCat.of k)) := ⟨rZ⟩
  let _ : Feta.Over (Spec (CommRingCat.of Kη)) := ⟨rF⟩
  ∀ n : ℕ, Module.finrank Kη (Cohomology MF n) ≤ Module.finrank k (Cohomology Mcentral n)

/-- The two literal cohomology equivalences supplied by the actual
closed/fraction physical square read the exact field-specialization
inequality on the two original weighted lines. Keep all four actual
schemes, structure morphisms and modules rigid in this transport. -/
private theorem actual_native_four_ground_line_betti_transport
    {Z Xclosed Xeta Feta : Scheme.{u}}
    (rZ : Z ⟶ Spec (CommRingCat.of k)) (r0 : Xclosed ⟶ Spec (CommRingCat.of k))
    (reta : Xeta ⟶ Spec (CommRingCat.of Kη)) (rF : Feta ⟶ Spec (CommRingCat.of Kη))
    (Mcentral : Z.Modules) (M0 : Xclosed.Modules) (Mη : Xeta.Modules) (MF : Feta.Modules)
    (hC : let _ : Z.Over (Spec (CommRingCat.of k)) := ⟨rZ⟩
      let _ : Xclosed.Over (Spec (CommRingCat.of k)) := ⟨r0⟩
      ∀ n : ℕ, Nonempty (Cohomology Mcentral n ≃ₗ[k] Cohomology M0 n))
    (hG : let _ : Xeta.Over (Spec (CommRingCat.of Kη)) := ⟨reta⟩
      let _ : Feta.Over (Spec (CommRingCat.of Kη)) := ⟨rF⟩
      ∀ n : ℕ, Nonempty (Cohomology Mη n ≃ₗ[Kη] Cohomology MF n))
    (hB : let _ : Xclosed.Over (Spec (CommRingCat.of k)) := ⟨r0⟩
      let _ : Xeta.Over (Spec (CommRingCat.of Kη)) := ⟨reta⟩
      ∀ n : ℕ, Module.finrank Kη (Cohomology Mη n) ≤ Module.finrank k (Cohomology M0 n)) :
    let _ : Z.Over (Spec (CommRingCat.of k)) := ⟨rZ⟩
    let _ : Feta.Over (Spec (CommRingCat.of Kη)) := ⟨rF⟩
    ∀ n : ℕ, Module.finrank Kη (Cohomology MF n) ≤ Module.finrank k (Cohomology Mcentral n) := by
  intro overZ overF n
  let _ : Z.Over (Spec (CommRingCat.of k)) := overZ
  let _ : Feta.Over (Spec (CommRingCat.of Kη)) := overF
  let _ : Xclosed.Over (Spec (CommRingCat.of k)) := ⟨r0⟩
  let _ : Xeta.Over (Spec (CommRingCat.of Kη)) := ⟨reta⟩
  obtain ⟨e0⟩ := hC n
  obtain ⟨eη⟩ := hG n
  calc
    Module.finrank Kη (Cohomology MF n) = Module.finrank Kη (Cohomology Mη n) :=
      eη.finrank_eq.symm
    _ ≤ Module.finrank k (Cohomology M0 n) := hB n
    _ = Module.finrank k (Cohomology Mcentral n) := e0.finrank_eq.symm

theorem actual_native_chosen_formal_physical_betti_comparison
    {G X E : Scheme.{u}} (b : G ⟶ X) (pE : X ⟶ E) (K : CommRingCat.{u})
    (sZero : Spec K ⟶ E) (cut : SecondPhysicalCut b (Limits.pullback.fst pE sZero))
    (α : K ⟶ CommRingCat.of k) (l : Spec (CommRingCat.of PS) ⟶ E)
    (M : G.Modules)
    (hPair : NativeChosenFormalHigherPair k b pE K sZero cut α l M)
    (hAll : NativeChosenFormalTotalAllFinite k (b ≫ pE) l M) :
    NativeChosenPhysicalBettiComparison k b pE K sZero cut α l M := by
  let fZ := cut.toFirstZero ≫ Limits.pullback.snd pE sZero
  let a := Limits.pullback.fst fZ (Spec.map α)
  let rZ := Limits.pullback.snd fZ (Spec.map α)
  let Mcentral := (Scheme.Modules.pullback a).obj ((Scheme.Modules.pullback cut.toTotal).obj M)
  let jA := Limits.pullback.fst (b ≫ pE) l
  let rA := Limits.pullback.snd (b ≫ pE) l
  let MA := (Scheme.Modules.pullback jA).obj M
  let i0 := Limits.pullback.fst rA c
  let r0 := Limits.pullback.snd rA c
  let M0 := (Scheme.Modules.pullback i0).obj MA
  let jeta := Limits.pullback.fst rA iη
  let reta := Limits.pullback.snd rA iη
  let Mη := (Scheme.Modules.pullback jeta).obj MA
  let feta := Limits.pullback.fst pE (iη ≫ l)
  let jF := Limits.pullback.fst b feta
  let rF := Limits.pullback.snd b feta ≫ Limits.pullback.snd pE (iη ≫ l)
  let MF := (Scheme.Modules.pullback jF).obj M
  have hClosed : NativeFormalChosenClosedCohomologyResult k (b ≫ pE) l
      a cut.toTotal rZ M := hPair.1
  have hFraction : NativeFormalGenericCohomologyComparisonResult k b pE l M := hPair.2
  obtain ⟨_hf,_hp,_e0,_hj0,_hr0,_hm0,hC0⟩ := hClosed
  obtain ⟨_eη,_hjη,_hrη,_hmη,hCη,_hGhigher⟩ := hFraction
  have hB : NativeChosenFormalLiteralBettiResult k (b ≫ pE) l M :=
    actual_native_chosen_formal_literal_betti_comparison k (b ≫ pE) l M hAll
  exact actual_native_four_ground_line_betti_transport k rZ r0 reta rF
    Mcentral M0 Mη MF hC0 hCη hB

end
end BiranII.NativeChosenFormalPhysicalBettiComparison
