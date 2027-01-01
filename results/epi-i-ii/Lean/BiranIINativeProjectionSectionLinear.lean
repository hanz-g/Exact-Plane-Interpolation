import BiranIINativePureSectionLinear
import EPIActualNativePullbackSections

/-! Literal native projection pairing on one open, retaining the
actual restricted scalar actions of the pushforward. Every element
of the second factor is explicitly read in its true source open
before the native pure-section linearity theorem is applied. -/
namespace BiranII.NativeProjectionSectionLinear
open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules EPI.ActualSiteTensorSection EPI.ActualNativePullbackSections
open BiranII.NativePureSectionLinear
open scoped AlgebraicGeometry TensorProduct
set_option autoImplicit false
noncomputable section
universe u

abbrev projectionTarget {X Y : Scheme.{u}} (p : X ⟶ Y)
    (T : Y.Modules) (M : X.Modules) : Y.Modules :=
  (pushforward p).obj (siteTensor ((pullback p).obj T) M)

def nativeProjectionSectionLinear {X Y : Scheme.{u}} (p : X ⟶ Y) (T : Y.Modules)
    (M : X.Modules) (U : Y.Opens) :
    Γ(T,U) ⊗[Γ(Y,U)] Γ((pushforward p).obj M,U) →ₗ[Γ(Y,U)]
      Γ(projectionTarget p T M,U) := by
  let P : X.Modules := (pullback p).obj T
  let V : X.Opens := p ⁻¹ᵁ U
  let N : Y.Modules := (pushforward p).obj M
  let C : Y.Modules := projectionTarget p T M
  let z (m : Γ(N,U)) : Γ(M,V) := m
  let pull (s : Γ(T,U)) : Γ(P,V) := actualNativePullSection p T U s
  refine TensorProduct.lift (LinearMap.mk₂ Γ(Y,U)
    (fun s m => (show Γ(C,U) from pureSection P M V (pull s) (z m))) ?_ ?_ ?_ ?_)
  · intro s t m
    change pureSection P M V (pull (s+t)) (z m) =
      pureSection P M V (pull s) (z m) + pureSection P M V (pull t) (z m)
    have h : pull (s+t) = pull s + pull t :=
      map_add (((pullbackPushforwardAdjunction p).unit.app T).app U).hom s t
    exact (congrArg (fun a => pureSection P M V a (z m)) h).trans
      (actual_native_pure_add_left P M V (pull s) (pull t) (z m))
  · intro r s m
    change pureSection P M V (pull (r • s)) (z m) =
      p.app U r • pureSection P M V (pull s) (z m)
    exact (congrArg (fun a => pureSection P M V a (z m))
      (actualNativePullSection_mul p T U r s)).trans
      (actual_native_pure_smul_left P M V (p.app U r) (pull s) (z m))
  · intro s m m'
    change pureSection P M V (pull s) (z m + z m') =
      pureSection P M V (pull s) (z m) + pureSection P M V (pull s) (z m')
    exact actual_native_pure_add_right P M V (pull s) (z m) (z m')
  · intro r s m
    change pureSection P M V (pull s) (p.app U r • z m) =
      p.app U r • pureSection P M V (pull s) (z m)
    exact actual_native_pure_smul_right P M V (p.app U r) (pull s) (z m)

theorem actual_native_projection_sectionLinear_pure
    {X Y : Scheme.{u}} (p : X ⟶ Y) (T : Y.Modules) (M : X.Modules)
    (U : Y.Opens) (s : Γ(T,U)) (m : Γ((pushforward p).obj M,U)) :
    nativeProjectionSectionLinear p T M U (s ⊗ₜ[Γ(Y,U)] m) =
      (show Γ(projectionTarget p T M,U) from
        pureSection ((pullback p).obj T) M (p ⁻¹ᵁ U)
          (actualNativePullSection p T U s) (show Γ(M,p ⁻¹ᵁ U) from m)) :=
  rfl

end
end BiranII.NativeProjectionSectionLinear
