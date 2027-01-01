import EPIPaperINodeLocalType

/-! Read both ends of each intrinsic node from any representative, using the projective ruling on the bridge. -/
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

def Old (p : Window K) (i : Option (Fin 9)) : Prop :=
  match p with
  | .plane _ => i = none
  | .old r _ _ => i = some r
  | .first _ _ => False

theorem fast_ends (p : Singular e (fast V)) :
    let α := fastLabel V (Quotient.mk _ p)
    Old p.val (oldEnd α) ∧
      ∃ M, Ruling (point e) (parameterAt (point e) α)
        (fiberAt p.val.xy (residualRows (fast V p.val))) M ∧
        ∀ j, FastContacts.Hit (point e) M 1 0 j ↔ bridgeEnd α = j := by
  obtain ⟨P,rfl⟩ := fast_surj V p
  dsimp only
  rw [fast_representative]
  have a := (read_spec P).component_eq
  have b := (read_spec P).frame_eq T
  rcases P with ⟨u,h⟩
  cases u <;> exact ⟨a,b⟩

theorem slow_ends (p : Singular e (slow V)) :
    let b := slowLabel V (Quotient.mk _ p)
    ∃ i z, p.val = .first i z ∧ Represents (SlowContacts.endVector (point e) b) i z ∧
      SlowContacts.SectionAt (V.slow.first i) z ∧ (SlowContacts.poleVector (V.slow.first i) z) 1 = 0 := by
  obtain ⟨P,rfl⟩ := slow_surj V p
  dsimp only
  rw [slow_representative]
  exact ⟨P.val.1,P.val.2,rfl,SlowContacts.endOf_spec P,
    (V.slow.section _ _ P.property.1).1,P.property.2⟩

end
end EPI.Incidence.Coble.SpecialNode
