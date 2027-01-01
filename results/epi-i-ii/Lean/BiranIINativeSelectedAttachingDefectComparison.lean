import BiranIINativeSelectedAttachingRankComparison
import BiranIINativeSelectedAttachingTargetComparison
import BiranIIActualRestrictionCokernelCodim

/-! Exact actual signed restriction defect (jet version) from genuine
native rank and actual attaching-target finrank. Separate from actual
derived H¹. No natural subtraction or replaced restriction map. -/
namespace BiranII.NativeSelectedAttachingDefectComparison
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

open BiranII.NativeSelectedAttachingRankComparison BiranII.NativeSelectedAttachingTargetComparison
open BiranII.ActualRestrictionCokernelCodim

def NativeAttachingJetDefectComparison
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
          (BiranII.atSites (fun a : s => n a.val) (fun a : s => coords a.val) (d+1))) ∧
    Module.finrank k Γ(nativePushPullLine D.subschemeι L,⊤) = d+1 ∧
    (Module.finrank k (Γ(nativePushPullLine D.subschemeι L,⊤) ⧸ LinearMap.range res) : ℤ) =
      (BiranII.jetLength (fun a : s => n a.val) : ℤ) - BiranII.tri d +
      Module.finrank k Γ(Lminus,⊤) -
      Module.finrank k (BiranII.Targets k (fun a : s => n a.val) ⧸
        LinearMap.range (BiranII.atSites (fun a : s => n a.val) (fun a : s => coords a.val) (d+1)))

theorem actual_native_selected_attaching_defect_comparison
    {B E : Scheme.{u}} (rB : B ⟶ Spec (CommRingCat.of k)) (b b' : B ⟶ E)
    (w w' : E ⟶ Proj GP)
    (H D : B.IdealSheafData) (L : B.Modules)
    {ι : Type v} (s : Finset ι) (coords : ι → k × k) (n : ι → ℕ) (d : ℕ) (P : Prop)
    (hRank : NativeAttachingJetRankComparison k rB b w H D L s coords n d P)
    (hTarget : NativeAttachingTargetComparison k rB b' w' D H L d) :
    NativeAttachingJetDefectComparison k rB b w H D L s coords n d P := by
  unfold NativeAttachingJetDefectComparison
  intro Lminus overB res
  let _ : B.Over (Spec (CommRingCat.of k)) := overB
  unfold NativeAttachingJetRankComparison at hRank
  obtain ⟨hP,hNeg,hNegZero,hDim⟩ := hRank
  unfold NativeAttachingTargetComparison at hTarget
  obtain ⟨_eR,_hRead,_hUnit,_eTrace,hTargetFin⟩ := hTarget
  let coker := BiranII.Targets k (fun a : s => n a.val) ⧸
    LinearMap.range (BiranII.atSites (fun a : s => n a.val) (fun a : s => coords a.val) (d+1))
  exact ⟨hP,hNeg,hNegZero,hDim,hTargetFin,
    actual_restriction_cokernel_codim res d (BiranII.jetLength (fun a : s => n a.val))
      (Module.finrank k Γ(Lminus,⊤)) (Module.finrank k coker) hTargetFin hDim⟩
end
end BiranII.NativeSelectedAttachingDefectComparison
