import EPIEllipticMarkedCubicInvariant
import EPIEllipticTateLineTateIncidence

/-! A single pair of affine coordinates or the point at infinity specifies a whole pencil. Its image tests all sections at once. -/
namespace EPI.Elliptic.MarkedCubic
noncomputable section
set_option autoImplicit false
open TauCeti WeierstrassCurve PowerSeries
variable {F : Type*} [NormedField F] [CompleteSpace F] [IsUltrametricDist F] [CharZero F]
    {S : Type*} [Field S] [Algebra F S] {q p v : Fˣ} (hq : ‖(q:F)‖ < 1)
    (d : Fin 6 → S)
open EPI.Elliptic.TateLine
variable (g : Axes S)

abbrev Mark (S : Type*) := Option (S × S)

def vanishes {S : Type*} [Field S] (u : Mark S) (a b d : S) : Prop :=
  match u with
  | none => d = 0
  | some (x,y) => a + b*x + d*y = 0

def Axes.locates (q v : Fˣ) (x y : S) : Prop :=
  g.first 1 x = algebraMap F S (tateUniformizationX q v) ∧
  g.second 1 x y = algebraMap F S (tateUniformizationY q v)

def Axes.represents (q v : Fˣ) (u : Mark S) : Prop :=
  match u with
  | none => v ∈ Subgroup.zpowers q
  | some (x,y) => v ∉ Subgroup.zpowers q ∧ g.locates q v x y

omit [CompleteSpace F] [CharZero F] [IsUltrametricDist F] in
theorem Axes.through {u : Mark S} (h : g.represents q v u) (a b d : S) :
    Incident q v (g.initial a b d) (g.middle b d) (g.last d) ↔ vanishes u a b d := by
  cases u with
  | none =>
    change v ∈ Subgroup.zpowers q at h
    simp only [Incident,h,not_true_eq_false,IsEmpty.forall_iff,
      true_implies,and_true,vanishes,g.infinity]
  | some u =>
    obtain ⟨x,y⟩ := u
    obtain ⟨n,hx,hy⟩ := h
    simp only [Incident,n,IsEmpty.forall_iff,not_false_eq_true,true_implies,true_and,
      vanishes,← hx,← hy,g.atPoint]

end
end EPI.Elliptic.MarkedCubic
