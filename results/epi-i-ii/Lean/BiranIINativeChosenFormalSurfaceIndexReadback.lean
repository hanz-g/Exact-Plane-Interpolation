import BiranIINativeFormalOriginalBaseEulerContrastAssembly
import BiranIINativeFourGroundDegreeZeroReadback
import BiranIINativePhysicalGenericSurfaceIndexLower

/-! Surface cutoff and genuine degree-zero section comparison for the very
same native chosen principal trait. The lower index inequality is a direct
consequence of the already actual two-fibre Euler calculation at cutoff 0,
with the manuscript's base H²=0 condition. No general semicontinuity or
full all-degree Euler truncation claim. The generic line MF is the literal
original iterated marked fibre, not a section-space surrogate. -/
namespace BiranII.NativeChosenFormalSurfaceIndexReadback
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open BiranII.OriginalSecondRelativeReesPhysicalCut
open BiranII.NativeFormalChosenClosedCohomology BiranII.NativeFormalGenericAllDegreeComparison
open BiranII.NativeChosenFormalAllDegreePair BiranII.PhysicalChosenResidueOriginalBaseEulerContrast
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u w w'
variable (k : Type u) [Field k]
local notation "PS" => (PowerSeries k)
local notation "Kη" => (FractionRing PS)
local notation "c" => (Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff : PS →+* k)))
local notation "iη" => (Spec.map (CommRingCat.ofHom (algebraMap PS Kη)))

set_option linter.dupNamespace false in
def NativeChosenFormalSurfaceIndexReadback
    {G X E Y : Scheme.{u}} (b : G ⟶ X) (pE : X ⟶ E) (K : CommRingCat.{u})
    (sZero : Spec K ⟶ E) (cut : SecondPhysicalCut b (pullback.fst pE sZero))
    (α : K ⟶ CommRingCat.of k) (l : Spec (CommRingCat.of PS) ⟶ E)
    (M : G.Modules) (π : Y ⟶ Spec (CommRingCat.of k)) (D₀ : Y.Modules)
    {ι : Type w} {Marks : ι → Type w'} (sH : Finset (Σ i, Marks i))
    (nH : (Σ i, Marks i) → ℕ) : Prop :=
  let fZ := cut.toFirstZero ≫ pullback.snd pE sZero
  let _Z := pullback fZ (Spec.map α)
  let a := pullback.fst fZ (Spec.map α)
  let rZ := pullback.snd fZ (Spec.map α)
  let Mcentral := (Scheme.Modules.pullback a).obj ((Scheme.Modules.pullback cut.toTotal).obj M)
  let jA := pullback.fst (b ≫ pE) l
  let pA := pullback.snd (b ≫ pE) l
  let MA := (Scheme.Modules.pullback jA).obj M
  let _Xclosed := pullback pA c
  let i0 := pullback.fst pA c
  let r0 := pullback.snd pA c
  let M0 := (Scheme.Modules.pullback i0).obj MA
  let _Xeta := pullback pA iη
  let jeta := pullback.fst pA iη
  let reta := pullback.snd pA iη
  let Mη := (Scheme.Modules.pullback jeta).obj MA
  let feta := pullback.fst pE (iη ≫ l)
  let _Feta := pullback b feta
  let jF := pullback.fst b feta
  let rF := pullback.snd b feta ≫ pullback.snd pE (iη ≫ l)
  let MF := (Scheme.Modules.pullback jF).obj M
  BiranII.NativeFourGroundDegreeZeroReadback.NativeFourGroundDegreeZeroReadbackData k Kη rZ r0 reta rF Mcentral M0 Mη MF ∧
  BiranII.NativePhysicalGenericSurfaceIndexLower.NativePhysicalGenericSurfaceIndexLowerData k Kη π rF D₀ MF (∑ a ∈ sH, BiranII.tri (nH a))


theorem actual_native_chosen_formal_surface_index_readback
    {G X E Y : Scheme.{u}} (b : G ⟶ X) (pE : X ⟶ E) (K : CommRingCat.{u})
    (sZero : Spec K ⟶ E) (cut : SecondPhysicalCut b (pullback.fst pE sZero))
    (α : K ⟶ CommRingCat.of k) (l : Spec (CommRingCat.of PS) ⟶ E)
    (M : G.Modules) (π : Y ⟶ Spec (CommRingCat.of k)) (D₀ : Y.Modules)
    {ι : Type w} {Marks : ι → Type w'} (sH : Finset (Σ i, Marks i))
    (nH : (Σ i, Marks i) → ℕ)
    (hP : NativeChosenFormalAllDegreePairResult k b pE K sZero cut α l M)
    (hEuler : NativeFormalTwoFibreOriginalBaseEulerResult k (b ≫ pE) l M π D₀ sH nH) :
    NativeChosenFormalSurfaceIndexReadback k b pE K sZero cut α l M π D₀ sH nH := by
  unfold NativeChosenFormalSurfaceIndexReadback
  intro fZ Z a rZ Mcentral jA pA MA Xclosed i0 r0 M0 Xeta jeta reta Mη
    feta Feta jF rF MF
  have hClosed : NativeFormalChosenClosedCohomologyResult k (b ≫ pE) l a cut.toTotal rZ M := hP.1
  obtain ⟨_hFlat,_hProper,_e0,_hJ0,_hR0,_hM0,hIso0⟩ := hClosed
  have hEta : NativeFormalGenericAllDegreeComparisonResult k b pE l M := hP.2
  obtain ⟨_eeta,_hJη,_hRη,_hMη,hIsoη⟩ := hEta
  have hE : NativeTwoFibreOriginalBaseEulerData k r0 reta π M0 Mη D₀ sH nH := hEuler
  have hRead : BiranII.NativeFourGroundDegreeZeroReadback.NativeFourGroundDegreeZeroReadbackData k Kη rZ r0 reta rF Mcentral M0 Mη MF :=
    BiranII.NativeFourGroundDegreeZeroReadback.actual_native_four_ground_degree_zero_readback k Kη rZ r0 reta rF Mcentral M0 Mη MF hIso0 hIsoη
      (hE.1 0) (hE.2.1 0)
  have hIndex : BiranII.NativePhysicalGenericSurfaceIndexLower.NativePhysicalGenericSurfaceIndexLowerData k Kη π rF D₀ MF (∑ a ∈ sH, BiranII.tri (nH a)) :=
    BiranII.NativePhysicalGenericSurfaceIndexLower.actual_native_physical_generic_surface_index_lower k Kη π reta rF D₀ Mη MF (∑ a ∈ sH, BiranII.tri (nH a))
      (hE.2.2 0).2.1 hRead.2.2.2.2.1 hRead.2.2.2.2.2
  exact ⟨hRead,hIndex⟩

/-- The new spelling is definitionally identical to the original predicate. -/
abbrev NativeChosenFormalSurfaceIndexReadbackData := @NativeChosenFormalSurfaceIndexReadback
end
end BiranII.NativeChosenFormalSurfaceIndexReadback
