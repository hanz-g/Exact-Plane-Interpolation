import BiranIINativeCanonicalBetaUpperReadback
import BiranIINativeHOneGlobalCokernel

/-! Rigid ground comparison for the SAME actual component and its
actual upper jet kernel. The cohomology ground instance is introduced
only in this small predicate and proof. This avoids escaping local
fvars when the original large geometric telescope is elaborated. -/
namespace BiranII.NativeActualComponentHZeroKernelComparison
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open BiranII.NativeCanonicalBetaUpperReadback BiranII.NativeIsoGroundGlobalSections
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u v

set_option linter.dupNamespace false in
def NativeActualComponentHZeroKernelComparison
    (k : Type u) [Field k] {X : Scheme.{u}} (rX : X ⟶ Spec (CommRingCat.of k))
    (M : X.Modules) {ι : Type v} (s : Finset ι)
    (coords : ι → k × k) (n : ι → ℕ) (d : ℕ) : Prop :=
    let _ : X.Over (Spec (CommRingCat.of k)) := ⟨rX⟩
    let KΓ := LinearMap.ker
      (BiranII.atSites (fun a : s => n a.val) (fun a : s => coords a.val) (d+1))
    FiniteDimensional k (Cohomology M 0) ∧
      Module.finrank k (Cohomology M 0) = Module.finrank k KΓ ∧
      Nonempty (Cohomology M 0 ≃ₗ[k] KΓ)

theorem actual_native_component_HZero_kernel_comparison_from_same_iso
    (k : Type u) [Field k] {X B : Scheme.{u}}
    (rX : X ⟶ Spec (CommRingCat.of k)) (rB : B ⟶ Spec (CommRingCat.of k))
    (M : X.Modules) (N : B.Modules) (e : B ≅ X)
    (hGround : e.hom ≫ rX = rB)
    (eLine : (Scheme.Modules.pullback e.hom).obj M ≅ N)
    {ι : Type v} (s : Finset ι) (coords : ι → k × k) (n : ι → ℕ) (d : ℕ)
    (hPos : NativeCanonicalUpperJetSections k rB N s coords n d) :
    NativeActualComponentHZeroKernelComparison k rX M s coords n d := by
  let _ : X.Over (Spec (CommRingCat.of k)) := ⟨rX⟩
  let _ : B.Over (Spec (CommRingCat.of k)) := ⟨rB⟩
  let _ : e.hom.IsOver (Spec (CommRingCat.of k)) := ⟨hGround⟩
  obtain ⟨ePos⟩ : Nonempty (Γ(N,⊤) ≃ₗ[k] LinearMap.ker
      (BiranII.atSites (fun a : s => n a.val) (fun a : s => coords a.val) (d+1))) := hPos
  let eG : Γ(M,⊤) ≃ₗ[k] Γ(N,⊤) :=
    (nativeActualIsoPullbackGroundSections k e M).trans
      (nativeActualModuleIsoGroundSections k eLine)
  let eH := ((cohomologyZeroBaseLinearEquiv k X M).trans eG).trans ePos
  exact ⟨Module.Finite.equiv eH.symm,eH.finrank_eq,⟨eH⟩⟩
end
end BiranII.NativeActualComponentHZeroKernelComparison
