import EPIPaperINodeRuling

/-! The contact belongs to the same uniquely tagged sheet in the model point functor. This tag uses both equations. -/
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

open EPI.Incidence.Coble.PlaneOverlap EPI.Incidence.Coble.CenterMeet
open EPI.Incidence.Coble.LabelFrame
variable [CharZero K] [IsAlgClosed K]

def OnSheet (p : Window K) (j : Fin 11) : Prop :=
  Tagged e (fast V p) (slow V p) (CenterMeet.residue p.xy) 1 0 j

theorem fast_tag (a : LabelFrame.Atlas V) (p : Singular e (fast V)) (j : Fin 11) :
    OnSheet V p.val j ↔ bridgeEnd (fastLabel V (Quotient.mk _ p)) = j := by
  obtain ⟨ν,n,c,d⟩ := fast_parameter V a p
  have w {α : Label} : Parallel ν (parameterAt (point e) α) ↔
      Parallel (parameterAt (point e) (fastLabel V (Quotient.mk _ p))) (parameterAt (point e) α) :=
    ⟨fun h => c.symm.trans n h,fun h =>
      c.trans (fun r => one_ne_zero (congrFun r 1 : (1:K) = 0)) h⟩
  rw [OnSheet,d.attachment,w,w,← at_bridge,parallel_pair,parallel_pair]
  simp [wedge,parameterAt,sub_eq_zero,(opens e).distinct.eq_iff,OnBridge]

theorem slow_parameter (a : LabelFrame.Atlas V) (p : Singular e (slow V)) :
    Located e (fast V p.val) (slow V p.val) p.val.xy
      (branch (point e) (none,slowLabel V (Quotient.mk _ p))) := by
  obtain ⟨i,z,t,b,_⟩ := slow_ends V p
  have h := (blocked_iff (regular_both V p.val p.property.1).2.2).mp p.property.2
  have w : eval p.val.xy (residualBase (slow V p.val)) = 0 := h.on_base
  rw [t] at w ⊢
  change eval z (MvPolynomial.map _ (V.slow.first i).base) = 0 at w
  rw [(a.spliceData.first i).same] at w
  obtain ⟨c,l,f⟩ := a.moving i z b.1 w
  rw [represented_unique (SlowContacts.separated (opens e)) b l]
  exact f

theorem slow_axis (a : LabelFrame.Atlas V) (p : Singular e (slow V)) :
    ReesChange.ModelPoint (slow V p.val) (CenterMeet.residue p.val.xy) 1 0 := by
  rw [(slow_parameter V a p).slow]
  cases slowLabel V (Quotient.mk _ p)
  · exact .inl rfl
  exact .inr rfl

end
end EPI.Incidence.Coble.SpecialNode
