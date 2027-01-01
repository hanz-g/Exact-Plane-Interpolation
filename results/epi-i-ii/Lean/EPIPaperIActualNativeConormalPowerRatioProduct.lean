import EPIPaperIActualNativeConormalPowerRatio

/-! The ratio in the actual common primitive section chart is multiplicative for the exact
native block power product, with naturality on the same open. -/
namespace EPI.NativeConormalRatio
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Opposite MonoidalCategory
open scoped AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry
open EPI.Incidence.Coble.ActualSecondGeometry
universe u
variable {X : Scheme.{u}}

private theorem native_tmulRight_from_scaled_frames
    (P Q : X.Modules) (U : X.Opens)
    (a b : Γ(X,U)) (s s' : Γ(P,U)) (t t' : Γ(Q,U))
    (hP : a • s = s') (hQ : b • t = t') :
    tmulRight P t' s' = (a*b) • tmulRight P t s := by
  have hA : tmulRight P t' s' = tmulRight P (b • t) (a • s) :=
    congrArg₂ (fun v : Γ(Q,U) => fun w : Γ(P,U) => tmulRight P v w) hQ.symm hP.symm
  have hB : tmulRight P (b • t) (a • s) = b • tmulRight P t (a • s) :=
    tmulRight_smul P b t (a • s)
  have hC : b • tmulRight P t (a • s) = b • (a • tmulRight P t s) :=
    congrArg (fun v : Γ(P ⊗ Q,U) => b • v) ((tmulRight P t).map_smul a s)
  have hD : b • (a • tmulRight P t s) = (a*b) • tmulRight P t s := by
    rw [smul_smul,mul_comm b a]
  exact hA.trans (hB.trans (hC.trans hD))

private theorem native_hom_scaled_frame_transport
    (P Q : X.Modules) (U : X.Opens) (f : P ⟶ Q)
    (r : Γ(X,U)) (s s' : Γ(P,U)) (t t' : Γ(Q,U))
    (hS : s' = r • s) (hT : f.app U s = t)
    (hRead : f.app U s' = t') : r • t = t' :=
  (congrArg (fun q : Γ(Q,U) => r • q) hT.symm).trans
    (((f.appₗ U).map_smul r s).symm.trans
      ((congrArg (fun q : Γ(P,U) => f.app U q) hS.symm).trans hRead))

theorem actual_native_conormal_power_ratio_product
    (M : InvertibleSheaf X) (z : Γ(M.obj,⊤)) (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (x : Γ((M.objTensorPow m).obj,⊤)) (y : Γ((M.objTensorPow n).obj,⊤)) :
    native_conormal_power_ratio M z (n+m) (by omega)
      (native_conormal_power_product M m n x y) =
      native_conormal_power_ratio M z m hm x * native_conormal_power_ratio M z n hn y := by
  let U := M.obj.nonvanishingLocus z
  let zU : Γ(M.obj,U) := M.obj.presheaf.map U.leTop.op z
  let A := M.objTensorPow m
  let B := M.objTensorPow n
  let C := M.objTensorPow (n+m)
  let e : A.obj ⊗ B.obj ≅ C.obj := TauCeti.tensorPowAddIso M.obj m n
  let a : Γ(X,U) := native_conormal_power_ratio M z m hm x
  let b : Γ(X,U) := native_conormal_power_ratio M z n hn y
  let zm : Γ(A.obj,U) := native_conormal_power_frame M z m
  let zn : Γ(B.obj,U) := native_conormal_power_frame M z n
  let xU : Γ(A.obj,U) := A.obj.presheaf.map U.leTop.op x
  let yU : Γ(B.obj,U) := B.obj.presheaf.map U.leTop.op y
  have hX : a • zm = xU := actual_native_conormal_power_ratio_spec M z m hm x
  have hY : b • zn = yU := actual_native_conormal_power_ratio_spec M z n hn y
  have hT := native_tmulRight_from_scaled_frames A.obj B.obj U a b zm xU zn yU hX hY
  have hPower : e.hom.app U (tmulRight A.obj zn zm) =
      native_conormal_power_frame M z (n+m) :=
    tensorPowAddIso_hom_app_tmulRight_tensorPowSection zU m n
  have hRestr : e.hom.app U (tmulRight A.obj yU xU) =
      C.obj.presheaf.map U.leTop.op (native_conormal_power_product M m n x y) :=
    (congrArg (fun q : Γ(A.obj ⊗ B.obj,U) => e.hom.app U q)
      (Scheme.Modules.map_tmulRight A.obj U.leTop y x).symm).trans
      (e.hom.mapPresheaf.naturality_apply U.leTop.op (tmulRight A.obj y x))
  apply actual_native_conormal_power_ratio_of_frame
  exact native_hom_scaled_frame_transport (A.obj ⊗ B.obj) C.obj U e.hom (a*b)
    (tmulRight A.obj zn zm) (tmulRight A.obj yU xU)
    (native_conormal_power_frame M z (n+m))
    (C.obj.presheaf.map U.leTop.op (native_conormal_power_product M m n x y))
    hT hPower hRestr

end
end EPI.NativeConormalRatio
