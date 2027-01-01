import EPIPaperISexticOriginalCobleDVRSecondActualConormalQuotientFrameRead
import Mathlib.Algebra.Group.Units.Equiv

/-! Under the true old-fibre quotient map, the selected normalized
Euler row whose g-coefficient is a unit gives an actual old conormal
basis. The tau-class is killed by the actual global native chain,
not by a replacement abstract quotient. This supplies the old
O_Gamma(4) normalization and preserves the actual selected row. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory Scheme.Modules
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K×K)
private abbrev Y := originalCobleDVRFirstGlued K v
private abbrev G := OriginalCobleActualStrictTransform K
private abbrev c := originalCobleDVRSecondCenterInclusion K v
private abbrev I := originalCobleDVRSecondCenter K v
private abbrev M : (G K).Modules := (Scheme.Modules.pullback (c K v)).obj (I K v).sheaf
private abbrev N : (G K).Modules :=
  (Scheme.Modules.pullback (originalCobleActualStrictTransformInclusion K)).obj
    (originalCobleStrictTransformIdeal K).sheaf
private abbrev O : (G K).Modules := SheafOfModules.unit (G K).ringCatSheaf
private abbrev p := originalCobleDVRSecondConormalGlobalOldMap K v
private abbrev τ := originalCobleDVRSecondConormalGlobalTauArrow K v
variable (r : OriginalCobleDVRSecondCentralPairIndex K v)
private abbrev R := Γ(Y K v,r.U.val)
private abbrev J := (I K v).ideal r.U
private abbrev Q := R K v r ⧸ J K v r
private abbrev W := (c K v)⁻¹ᵁ r.U.val
private abbrev B := Γ(G K,W K v r)
private abbrev σ := originalCobleDVRSecondActualConormalQuotientStructureRingIso K v r.U
private abbrev q := Ideal.Quotient.mk (J K v r)
private abbrev e := originalCobleDVRSecondActualConormalPairNativeLinearFrame K v r
private abbrev z := originalCobleDVRSecondActualNativeConormalClass K v r.U
private abbrev g₀ := originalCobleDVRSecondActualConormalGPulledSection K v r
private abbrev t₀ := originalCobleDVRSecondActualConormalTauPulledSection K v r

theorem original_Coble_DVR_second_actual_old_conormal_image_tau_zero :
    (p K v).app (W K v r) (t₀ K v r)=0 := by
  have h := congrArg (fun f : O K⟶N K => f.app (W K v r) (1:B K v r))
    (original_Coble_DVR_second_actual_conormal_global_chain_zero K v)
  have h' : (p K v).app (W K v r) ((τ K v).app (W K v r) (1:B K v r))=0 := h
  exact (congrArg ((p K v).app (W K v r)).hom
    (original_Coble_DVR_second_actual_conormal_tau_pair_value K v r).symm).trans h'

theorem original_Coble_DVR_second_actual_old_conormal_image_row_read
    (x : J K v r) (a b : R K v r)
    (hx : x.val=a*r.tτ.val+b*r.tg.val) :
    (p K v).app (W K v r) (z K v r x) =
      σ K v r (q K v r b) • (p K v).app (W K v r) (g₀ K v r) := by
  let _ : Module (B K v r) Γ(M K v,W K v r) := inferInstance
  let _ : Module (B K v r) Γ(N K,W K v r) := inferInstance
  let h := (p K v).app (W K v r)
  let f := σ K v r (q K v r a)
  let d := σ K v r (q K v r b)
  let t : Γ(M K v,W K v r) := t₀ K v r
  let g : Γ(M K v,W K v r) := g₀ K v r
  have hE : z K v r x = f • t+d • g :=
    (original_Coble_DVR_second_actual_conormal_native_row_frame_read K v r a b x hx).trans
      (original_Coble_DVR_second_actual_conormal_pair_native_linear_frame_read K v r f d)
  have hT : h (f • t)=f • h t := Scheme.Modules.Hom.app_smul (p K v) f t
  have hG : h (d • g)=d • h g := Scheme.Modules.Hom.app_smul (p K v) d g
  have hzero : h t=0 := original_Coble_DVR_second_actual_old_conormal_image_tau_zero K v r
  exact (congrArg h.hom hE).trans ((map_add h.hom _ _).trans
    ((congrArg₂ (·+·) hT hG).trans (by rw [hzero,smul_zero,zero_add])))

theorem original_Coble_DVR_second_actual_old_conormal_image_unit_row_basis
    (x : J K v r) (a b : R K v r) (u : (Q K v r)ˣ)
    (hx : x.val=a*r.tτ.val+b*r.tg.val) (hb : q K v r b=(u:Q K v r)) :
    Function.Bijective (fun d : B K v r =>
      d • (p K v).app (W K v r) (z K v r x)) := by
  let _ : Module (B K v r) Γ(N K,W K v r) := inferInstance
  let u' : (B K v r)ˣ := Units.map (σ K v r).toRingHom.toMonoidHom u
  let g := (p K v).app (W K v r) (g₀ K v r)
  have hRead : (p K v).app (W K v r) (z K v r x)=(u':B K v r) • g :=
    (original_Coble_DVR_second_actual_old_conormal_image_row_read K v r x a b hx).trans
      (congrArg (fun z : B K v r => z • g) (congrArg (σ K v r) hb))
  have hG : Function.Bijective (fun d : B K v r => d • g) :=
    original_Coble_DVR_second_actual_conormal_g_image_basis K v r
  have H : Function.Bijective (fun d : B K v r => (d*(u':B K v r)) • g) :=
    hG.comp (Units.mulRight u').bijective
  have hEq : (fun d : B K v r => (d*(u':B K v r)) • g) =
      (fun d : B K v r => d • (p K v).app (W K v r) (z K v r x)) := by
    funext d
    exact (mul_smul d (u':B K v r) g).trans (congrArg (d • ·) hRead.symm)
  exact (congrArg Function.Bijective hEq).mp H

end EPIPaperISexticProj.E0AlgebraicSpecialization
