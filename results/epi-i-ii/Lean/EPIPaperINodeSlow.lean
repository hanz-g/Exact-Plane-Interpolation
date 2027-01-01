import EPIPaperINodeFast

/-! On the slow fibre the two points lie on the first exceptional curve. The other exceptional charts and all ordinary charts lift. -/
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

variable [CharZero K] [IsAlgClosed K]

theorem no_slow_plane (b : PlanePatch K) (p : Allowed e (.plane b)) :
    ¬ Blocked (slow V (.plane b)) b.coord := by
  intro h
  have t := (blocked_iff (regular_both V (.plane b) p).2.2).mp h
  have u : SlowContacts.Hit (slowPlane V b) b.coord := ⟨t.on_base,t.on_lead⟩
  cases b with
  | front _ => exact V.more.mainSlow.avoids _ u
  | center _ => exact V.more.thirdSlow.avoids _ u
  | back _ => exact V.slow.line_eq.avoids _ u

def slowNode (a : SlowContacts.Points V.slow) : Singular e (slow V) :=
  ⟨.first a.val.1 a.val.2,(SlowContacts.endOf_spec a).1,
    node_blocked (V.slow.transverse a.property)⟩

theorem slow_inj : Function.Injective (slowNode V) := by
  intro a b h
  have z := congrArg Subtype.val h
  exact Subtype.ext (Prod.ext (Window.first.inj z).1 (Window.first.inj z).2)

theorem slow_surj : Function.Surjective (slowNode V) := by
  rintro ⟨b,p,w⟩
  have h := (blocked_iff (regular_both V b p).2.2).mp w
  have u : SlowContacts.Hit (slow V b) b.xy := ⟨h.on_base,h.on_lead⟩
  cases b with
  | plane b => exact (no_slow_plane V b p w).elim
  | old r i z => exact ((V.slow.old_eq r i).avoids z u).elim
  | first i z => exact ⟨⟨(i,z),u⟩,rfl⟩

def slowEquiv : SlowContacts.Points V.slow ≃ Singular e (slow V) :=
  Equiv.ofBijective _ ⟨slow_inj V,slow_surj V⟩

end
end EPI.Incidence.Coble.SpecialNode
