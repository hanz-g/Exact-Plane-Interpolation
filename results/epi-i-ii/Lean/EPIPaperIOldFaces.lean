import EPIPaperINodeGraph

/-! The old sides of the special fibers, before taking their quotients by the overlaps. -/
namespace EPI.Incidence.Coble.SpecialNode
noncomputable section
set_option autoImplicit false
open EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.PlaneBlowup EPI.Incidence.Coble.FastSmooth
open EPI.Incidence.Coble.MarkedSlice EPI.Incidence.Coble.NodeLocal EPI.Incidence.Coble.LocalDisk
open EPI.Incidence.Coble.Normal
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Image Bridge EPI.Leading
variable {K : Type*} [Field K] {m : ℕ} {z : Fin 2 → K} {S : Expansion K m}

open EPI.Incidence.Coble.FastContacts EPI.Incidence.Coble.FastCurve
variable {e : FieldOfDefinition →+* K} {v : Ten → Geometric K × Geometric K}
    {f s : Bin (Geometric K)} {T : FastContacts.Family e v f}
    (V : Cover T s)

def OnOld (S : Expansion K m) (z : Fin 2 → K) : Prop :=
  eval z (residualRows S 0) = 0

theorem plane_line (b : PlanePatch K) :
    OnOld (fast V (.plane b)) b.coord ↔ b.pt 1 = 0 := by
  cases b with
  | front p =>
    have a : residualRows V.more.affineFast 0 = X 0 :=
      (V.more.main.2.1 0).trans V.center.line
    change eval (markCoordinate p) (residualRows V.more.affineFast 0) = 0 ↔ _
    rw [a,eval_X];exact Iff.rfl
  | back z =>
    change eval z (specialLayers T.line 0) = 0 ↔ _
    rw [V.centers.plane_layers,lastLayers,Function.comp_apply,sheet_zero V.seed.base,last_X]
    change eval z (X 1) = 0 ↔ _
    rw [eval_X];exact Iff.rfl
  | center z =>
    have p : residualRows V.more.middleFast 0 = 1 := by
      rw [show residualRows V.more.middleFast 0 = _ from V.more.third.2.1 0,
        middleLayers,Function.comp_apply,sheet_zero V.seed.base,middle_X]
      rfl
    change eval z (residualRows V.more.middleFast 0) = 0 ↔ _
    rw [p,map_one];exact Iff.rfl

include V in
theorem radial (r : Fin 9) (i : Fin 2) :
    residualRows (T.old r i) 0 =
      X 0 * (X 0 * PlaneBlowup.ray i (X 1) 0 + C (site (point e) (indexOf r)).1) := by
  change specialLayers (T.old r i) 0 = _
  rw [V.centers.old_layers,oldLayer,ite_eq_left rfl,V.center.line,blow_X]
  rfl

theorem old_always (r : Fin 9) (i : Fin 2) (a : z 0 = 0) :
    OnOld (fast V (.old r i z)) z := by
  change eval z (residualRows (T.old r i) 0) = 0
  rw [radial V,map_mul,eval_X,a,zero_mul]

theorem slow_exactly {p : Window K} (a : Allowed e p) :
    OnOld (slow V p) p.xy ↔ ∃ i z, p = .first i z := by
  cases p with
  | first i z =>
    have h : residualRows (V.slow.first i) 0 = X 0 := (V.slow.first_eq i).leading
    exact iff_of_true (by change eval z (residualRows (V.slow.first i) 0) = 0;rw [h,eval_X];exact a) ⟨i,z,rfl⟩
  | old r i z =>
    have h : residualRows (V.slow.old r i) 0 = 1 := (V.slow.old_eq r i).leading
    simp [OnOld,slow,h]
  | plane b =>
    have h : residualRows (slowPlane V b) 0 = 1 := by
      cases b with
      | front _ => exact V.more.mainSlow.leading
      | back _ => exact V.slow.line_eq.leading
      | center _ => exact V.more.thirdSlow.leading
    simp [OnOld,slow,h]

end
end EPI.Incidence.Coble.SpecialNode
