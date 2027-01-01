import EPIActualNativeSiteTensorPowerPureSection

/-! A typed generic zero and successor step for exactly the chosen
native tensor-power recursion. This removes large scheme-level
definitional expansion from the actual signed W frame proof.
The same native pure section and official left tensor congruence
are retained, with exact values on each true open. -/
noncomputable section
namespace EPI.ActualNativeRegularIdealTensorPower
open AlgebraicGeometry CategoryTheory Scheme.Modules
open EPI.ActualSiteTensorSection EPI.ActualNativeSiteTensorTrivialFactors
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u

theorem actual_native_tensor_power_frame_zero_readback
    {X : Scheme.{u}} {M N P : X.Modules}
    (a : nativeSiteTensorPower X M 0 ≅ N) (b : N ≅ P)
    (U : X.Opens) (s : Γ(M,U)) (t : Γ(N,U)) (w : Γ(P,U))
    (ha : a.hom.app U (1 : Γ(X,U)) = t) (hb : b.hom.app U t = w) :
    (a ≪≫ b).hom.app U (nativeSiteTensorPowerPureSection M U s 0) = w := by
  change b.hom.app U (a.hom.app U (1 : Γ(X,U))) = w
  exact (congrArg (b.hom.app U).hom ha).trans hb

theorem actual_native_tensor_power_frame_succ_readback
    {X : Scheme.{u}} {M N P Q : X.Modules} (n : ℕ)
    (a : nativeSiteTensorPower X M n ≅ N) (b : siteTensor N M ≅ P) (c : P ≅ Q)
    (U : X.Opens) (s : Γ(M,U)) (t : Γ(N,U)) (w : Γ(P,U)) (z : Γ(Q,U))
    (ha : a.hom.app U (nativeSiteTensorPowerPureSection M U s n) = t)
    (hb : b.hom.app U (pureSection N M U t s) = w)
    (hc : c.hom.app U w = z) :
    Scheme.Modules.Hom.app (X := X)
      (TauCeti.SheafOfModules.tensorProductCongrLeft X.sheaf (N := M) a ≪≫ b ≪≫ c).hom U
      (nativeSiteTensorPowerPureSection M U s (n+1)) = z := by
  let A := nativeSiteTensorPower X M n
  let eL : siteTensor A M ≅ siteTensor N M :=
    TauCeti.SheafOfModules.tensorProductCongrLeft X.sheaf (N := M) a
  let r := nativeSiteTensorPowerPureSection M U s n
  have hL : eL.hom.app U (pureSection A M U r s) = pureSection N M U t s :=
    (pureSection_tensorCongrLeft a U r s).trans
      (congrArg (fun x : Γ(N,U) => pureSection N M U x s) ha)
  change c.hom.app U (b.hom.app U (eL.hom.app U (pureSection A M U r s))) = z
  exact (congrArg (fun x : Γ(siteTensor N M,U) => c.hom.app U (b.hom.app U x)) hL).trans
    ((congrArg (c.hom.app U).hom hb).trans hc)

end EPI.ActualNativeRegularIdealTensorPower
