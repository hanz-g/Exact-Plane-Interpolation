import EPIPaperINodeIndependent
import EPI.SeamLabelResult

/-! Relate the unlabelled nodal locus to the normalized parameter of the common seam. -/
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

def AtParameter (p : Window K) (u : Fin 2 → K) : Prop :=
  ∃ ν, ν ≠ 0 ∧ Parallel ν u ∧ Located e (fast V p) (slow V p) p.xy ν

theorem fast_parameter (a : LabelFrame.Atlas V) (p : Singular e (fast V)) :
    AtParameter V p.val (parameterAt (point e) (fastLabel V (Quotient.mk _ p))) := by
  obtain ⟨d,rfl⟩ := fast_surj V p
  rw [fast_representative]
  have l := read_spec d
  have t := fast_allowed d
  generalize FastContacts.read d = α at *
  rcases d with ⟨u,g,h⟩
  cases u with
  | plane z =>
    obtain ⟨k,rfl,rfl⟩ := l
    obtain ⟨ν,n,q,f⟩ := a.ordinary .last _ t.2 h.on_base
    refine ⟨ν,n,unique_away (opens e) (point_solves e)
      ((conductor_outside _ _).mpr (FastSmooth.no_branch e t.2 q n))
      (fun r => one_ne_zero (congrFun r 1 : (1:K) = 0)) ?_,f⟩
    exact q.symm.trans (plane_nonzero (.back _))
      (Parallel.of_scale (presents (opens e) (point_solves e) k))
  | above r i z =>
    obtain ⟨b,rfl,v⟩ := l
    obtain ⟨c,w,f⟩ := a.older r i z g h.on_base
    obtain rfl := represented_unique (old_separated e r) v w
    exact ⟨parameterAt (point e) _,fun h => one_ne_zero (congrFun h 1 : (1:K) = 0),refl_line _,f⟩

end
end EPI.Incidence.Coble.SpecialNode
