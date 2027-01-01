import BiranIINativeAttachingRestrictionJetRank
import BiranIINativeCanonicalBetaJetComparison
import BiranIINativeSelectedAttachingKernelComparison

/-! Fixed actual native ground rank statement. Its signed lower line,
actual restriction adjunction map and genuine marked eval use the
same selected geometry witness. The result uses the specified jet
cokernel, not an asserted derived H¹. -/
namespace BiranII.NativeSelectedAttachingRankComparison
open AlgebraicGeometry CategoryTheory Scheme.Modules
open EPI.ActualSiteTensorSection
open BiranII.NativeClosedLineDiagram BiranII.NativePushforwardGlobalSectionsCokernel
open BiranII.NativeSelectedAttachingRestrictionKernel BiranII.NativeSelectedAttachingKernelComparison
open BiranII.NativeCanonicalBetaJetComparison BiranII.NativeAttachingRestrictionJetRank
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
noncomputable section
universe u v
variable (k : Type u) [Field k]
local notation "GP" => (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k)

def NativeAttachingJetRankComparison
    {B E : Scheme.{u}} (rB : B ⟶ Spec (CommRingCat.of k)) (b : B ⟶ E) (w : E ⟶ Proj GP)
    (H D : B.IdealSheafData) (L : B.Modules)
    {ι : Type v} (s : Finset ι) (coords : ι → k × k) (n : ι → ℕ) (d : ℕ) (P : Prop) : Prop :=
    let Lminus := sameNativeWeightedDegree k b w H ((d : ℤ)-1)
    let _ : B.Over (Spec (CommRingCat.of k)) := ⟨rB⟩
    let res := nativeActualGroundSectionsMap k (nativePushPullLineUnit D.subschemeι L)
    P ∧
    (0 < d → Nonempty (LinearMap.ker res ≃ₗ[k] LinearMap.ker
      (BiranII.atSites (fun a : s => n a.val) (fun a : s => coords a.val) d))) ∧
    (d = 0 → Subsingleton (LinearMap.ker res)) ∧
    Module.finrank k (LinearMap.range res) + Module.finrank k Γ(Lminus,⊤) +
      BiranII.jetLength (fun a : s => n a.val) =
      BiranII.tri (d+1) + Module.finrank k
        (BiranII.Targets k (fun a : s => n a.val) ⧸ LinearMap.range
          (BiranII.atSites (fun a : s => n a.val) (fun a : s => coords a.val) (d+1)))

theorem canonical_beta_geometry_readback
    {B E : Scheme.{u}} (rB : B ⟶ Spec (CommRingCat.of k)) (b : B ⟶ E) (w : E ⟶ Proj GP)
    (H : B.IdealSheafData) (L : B.Modules)
    {ι : Type v} (s : Finset ι) (coords : ι → k × k) (n : ι → ℕ) (d : ℕ) (P : Prop)
    (hBeta : CanonicalBetaJetComparison k rB b w H L s coords n d P) : P := by
  unfold CanonicalBetaJetComparison at hBeta
  exact hBeta.2.2.2.2

theorem actual_native_selected_attaching_rank_comparison
    {B E : Scheme.{u}} (rB : B ⟶ Spec (CommRingCat.of k)) (b : B ⟶ E) (w : E ⟶ Proj GP)
    (H D : B.IdealSheafData) (L : B.Modules)
    {ι : Type v} (s : Finset ι) (coords : ι → k × k) (n : ι → ℕ) (d : ℕ) (P : Prop)
    (hBeta : CanonicalBetaJetComparison k rB b w H L s coords n d P)
    (hAttach : NativeAttachingRestrictionKernelComparison k rB b w H D L (d : ℤ)) :
    NativeAttachingJetRankComparison k rB b w H D L s coords n d P := by
  unfold NativeAttachingJetRankComparison
  intro Lminus overB res
  let _ : B.Over (Spec (CommRingCat.of k)) := overB
  unfold CanonicalBetaJetComparison at hBeta
  unfold NativeAttachingRestrictionKernelComparison at hAttach
  obtain ⟨hNeg,hNegZero,⟨ePositive⟩,_eF,hP⟩ := hBeta
  obtain ⟨eK⟩ := hAttach
  exact ⟨hP,actual_native_attaching_restriction_jet_rank k L Lminus D
    (fun a : s => n a.val) (fun a : s => coords a.val) d ePositive eK hNeg hNegZero⟩
end
end BiranII.NativeSelectedAttachingRankComparison
