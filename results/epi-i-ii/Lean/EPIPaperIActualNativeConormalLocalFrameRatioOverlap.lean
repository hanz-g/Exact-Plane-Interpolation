import EPIPaperIActualNativeConormalPowerRatio

/-! Exact comparison between an actual local frame and the primitive section frame. On the
same overlap W∩{z≠0}, a^n times the native q/z^n ratio equals the actual coefficient of q
in the local frame e^n, where z=a·e. This is the local pole-order bridge, not a chosen
rational function identification or a generic basis of sections. -/
namespace EPI.NativeConormalRatio
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Opposite MonoidalCategory
open scoped AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry
universe u
variable {D : Scheme.{u}}

private theorem native_module_restrict_from_top
    (P : D.Modules) (W V : D.Opens) (l : V ⟶ W) (q : Γ(P,⊤)) :
    P.presheaf.map l.op (P.presheaf.map W.leTop.op q) = P.presheaf.map V.leTop.op q := by
  have h := congrArg (fun i : op (⊤ : D.Opens) ⟶ op V => P.presheaf.map i q)
    (Subsingleton.elim (W.leTop.op ≫ l.op) V.leTop.op)
  simpa only [Functor.map_comp_apply] using h

private theorem native_module_restrict_scaled_frame
    (P : D.Modules) (W V : D.Opens) (l : V ⟶ W)
    (b : Γ(D,W)) (s : Γ(P,W)) (sV : Γ(P,V)) (q : Γ(P,⊤))
    (hb : b • s = P.presheaf.map W.leTop.op q)
    (hFrame : P.presheaf.map l.op s = sV) :
    D.presheaf.map l.op b • sV = P.presheaf.map V.leTop.op q :=
  (congrArg (fun t : Γ(P,V) => D.presheaf.map l.op b • t) hFrame.symm).trans
    ((Scheme.Modules.map_smul P l b s).symm.trans
      ((congrArg (fun t : Γ(P,W) => P.presheaf.map l.op t) hb).trans
        (native_module_restrict_from_top P W V l q)))

private theorem native_scaled_frame_cancel
    (P : D.Modules) (V : D.Opens) (a r b : Γ(D,V))
    (e z q : Γ(P,V)) [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible D P]
    (hGen : V ≤ P.nonvanishingLocus e)
    (hZ : z = a • e) (hR : r • z = q) (hB : b • e = q) : a*r = b := by
  apply Scheme.Modules.injective_smul_of_le_nonvanishingLocus hGen
  exact (congrArg (fun t : Γ(D,V) => t • e) (mul_comm a r)).trans
    ((mul_smul _ _ _).trans
      ((congrArg (fun t : Γ(P,V) => r • t) hZ.symm).trans (hR.trans hB.symm)))

theorem actual_native_conormal_local_frame_ratio_overlap
    (M : InvertibleSheaf D) (z : Γ(M.obj,⊤))
    (W : D.Opens) (e : Γ(M.obj,W))
    (he : M.obj.nonvanishingLocus e = W)
    (a : Γ(D,W)) (ha : a • e = M.obj.presheaf.map W.leTop.op z)
    (n : ℕ) (hn : 0 < n) (q : Γ((M.objTensorPow n).obj,⊤))
    (b : Γ(D,W)) (hb : b • tensorPowSection e n =
      (M.objTensorPow n).obj.presheaf.map W.leTop.op q) :
    let U := M.obj.nonvanishingLocus z
    let V := W ⊓ U
    let l : V ⟶ W := homOfLE inf_le_left
    let r : V ⟶ U := homOfLE inf_le_right
    (D.presheaf.map l.op a)^n *
      D.presheaf.map r.op (native_conormal_power_ratio M z n hn q) =
        D.presheaf.map l.op b := by
  intro U V l r
  let P := (M.objTensorPow n).obj
  let eV : Γ(M.obj,V) := M.obj.presheaf.map l.op e
  let zV : Γ(M.obj,V) := M.obj.presheaf.map V.leTop.op z
  let aV : Γ(D,V) := D.presheaf.map l.op a
  let bV : Γ(D,V) := D.presheaf.map l.op b
  let ρV : Γ(D,V) := D.presheaf.map r.op (native_conormal_power_ratio M z n hn q)
  let qV : Γ(P,V) := P.presheaf.map V.leTop.op q
  have hZ := native_module_restrict_scaled_frame M.obj W V l a e eV z ha rfl
  have hB := native_module_restrict_scaled_frame P W V l b (tensorPowSection e n)
    (tensorPowSection eV n) q hb (Scheme.Modules.map_tensorPowSection l e n)
  have hFrame : P.presheaf.map r.op (native_conormal_power_frame M z n) =
      tensorPowSection zV n :=
    (Scheme.Modules.map_tensorPowSection r (M.obj.presheaf.map U.leTop.op z) n).trans
      (congrArg (fun s : Γ(M.obj,V) => tensorPowSection s n)
        (native_module_restrict_from_top M.obj U V r z))
  have hR := native_module_restrict_scaled_frame P U V r
    (native_conormal_power_ratio M z n hn q) (native_conormal_power_frame M z n)
    (tensorPowSection zV n) q (actual_native_conormal_power_ratio_spec M z n hn q) hFrame
  have hZpow := (congrArg (fun s : Γ(M.obj,V) => tensorPowSection s n) hZ.symm).trans
    (tensorPowSection_smul aV eV n)
  have hOpen := Scheme.Modules.nonvanishingLocus_tensorPowSection eV hn
  have hBase : M.obj.nonvanishingLocus eV = V ⊓ W :=
    (Scheme.Modules.nonvanishingLocus_map l e).trans
      (congrArg (fun O : D.Opens => V ⊓ O) he)
  have hGen : V ≤ @Scheme.Modules.nonvanishingLocus D P (M.objTensorPow n).property V (tensorPowSection eV n) :=
    (le_inf le_rfl inf_le_left).trans (hOpen.trans hBase).symm.le
  exact @native_scaled_frame_cancel D P V (aV^n) ρV bV
    (tensorPowSection eV n) (tensorPowSection zV n) qV (M.objTensorPow n).property hGen hZpow hR hB

end
end EPI.NativeConormalRatio
