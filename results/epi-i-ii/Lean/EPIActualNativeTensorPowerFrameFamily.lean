import EPIActualNativeSiteTensorPowerPureSection

/-! An opaque native power frame predicate on an actual typed module
family. The exact native comparison and pure section are retained.
Induction uses only the predicate; the independent iff exposes its
literal actual value. This is an elaboration boundary, not additional
geometric assumptions or a different tensor construction. -/
noncomputable section
namespace EPI.ActualNativeRegularIdealTensorPower
open AlgebraicGeometry CategoryTheory Scheme.Modules
open EPI.ActualNativeSiteTensorTrivialFactors EPI.ActualSiteTensorSection
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
structure NativeTensorPowerFrameFamily (X : Scheme.{u}) (M : X.Modules)
    (U : X.Opens) (s : Γ(M,U)) where
  line : ℕ → X.Modules
  comparison : (k : ℕ) → nativeSiteTensorPower X M k ≅ line k
  frame : (k : ℕ) → Γ(line k,U)

@[irreducible] def nativeTensorPowerFrameReadback
    {X : Scheme.{u}} {M : X.Modules} {U : X.Opens} {s : Γ(M,U)}
    (D : NativeTensorPowerFrameFamily X M U s) (k : ℕ) : Prop :=
  Scheme.Modules.Hom.app (X := X) (D.comparison k).hom U
    (nativeSiteTensorPowerPureSection M U s k) = D.frame k

theorem nativeTensorPowerFrameReadback_iff
    {X : Scheme.{u}} {M : X.Modules} {U : X.Opens} {s : Γ(M,U)}
    (D : NativeTensorPowerFrameFamily X M U s) (k : ℕ) :
    nativeTensorPowerFrameReadback D k ↔
      Scheme.Modules.Hom.app (X := X) (D.comparison k).hom U
        (nativeSiteTensorPowerPureSection M U s k) = D.frame k := by
  unfold nativeTensorPowerFrameReadback
  rfl

theorem nativeTensorPowerFrameReadback_all
    {X : Scheme.{u}} {M : X.Modules} {U : X.Opens} {s : Γ(M,U)}
    (D : NativeTensorPowerFrameFamily X M U s)
    (h₀ : nativeTensorPowerFrameReadback D 0)
    (hS : ∀ k : ℕ, nativeTensorPowerFrameReadback D k →
      nativeTensorPowerFrameReadback D (k+1)) (k : ℕ) :
    nativeTensorPowerFrameReadback D k :=
  Nat.rec (motive := nativeTensorPowerFrameReadback D) h₀ hS k

end EPI.ActualNativeRegularIdealTensorPower
