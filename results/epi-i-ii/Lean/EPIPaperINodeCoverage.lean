import EPIPaperINodeLoops

/-! Every point of the ten-site blow-up has an allowed chart. Above a site specify a tangent direction. -/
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

def centre (e : FieldOfDefinition →+* K) (p : Window K) : Fin 3 → K :=
  match p with
  | .plane b => b.pt
  | .old r _ _ => planePoint (site (point e) (indexOf r))
  | .first _ _ => planePoint (site (point e) 0)

def direction (p : Window K) (u : Fin 2 → K) : Prop :=
  match p with
  | .plane _ => True
  | .old _ i z | .first i z => Represents u i z

def At (e : FieldOfDefinition →+* K) (R : Fin 3 → K) (u : Fin 2 → K) (p : Window K) :=
  Allowed e p ∧ Parallel R (centre e p) ∧ direction p u

variable [CharZero K]

theorem covers (e : FieldOfDefinition →+* K) (R : Fin 3 → K)
    (u : Fin 2 → K) (n : u ≠ 0) : ∃ p, At e R u p := by
  by_cases h : OnMark (point e) R
  · obtain ⟨j,b⟩ := mark_cover e R h
    obtain ⟨i,z,d⟩ := ray_cover n
    rcases cases_index j with rfl|⟨r,rfl⟩
    · exact ⟨.first i z,d.1,b,d⟩
    exact ⟨.old r i z,d.1,b,d⟩
  obtain ⟨b,l,r⟩ := ordinary_cover R h
  exact ⟨.plane b,r,l,trivial⟩

theorem centre_eq {j i : Ten}
    (h : Parallel (planePoint (site (point e) j)) (planePoint (site (point e) i))) : j = i := by
  apply sites_injective e
  apply Prod.ext
  · simpa [planePoint] using h 1 0
  simpa [planePoint] using h 2 0

omit [CharZero K] in
theorem centre_mark {j : Ten} {R : Fin 3 → K}
    (p : Parallel R (planePoint (site (point e) j))) : OnMark (point e) R :=
  ⟨ordered j,p.trans (plane_nonzero (.front _)) (mark_at e j)⟩

end
end EPI.Incidence.Coble.SpecialNode
