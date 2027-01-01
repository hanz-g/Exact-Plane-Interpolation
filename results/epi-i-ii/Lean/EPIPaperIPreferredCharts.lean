import EPIPaperIObstructedNode
import EPI.FastContactsLoops

/-! Choose one ordinary chart for each projective point and allow both charts for exceptional directions. -/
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

inductive Window (K : Type*) where
  | plane (b : PlanePatch K)
  | old (r : Fin 9) (i : Fin 2) (z : Fin 2 → K)
  | first (i : Fin 2) (z : Fin 2 → K)

def preferred : PlanePatch K → Prop
  | .front p => p.2 = 0
  | .back _ => True
  | .center z => z = 0

def Allowed (e : FieldOfDefinition →+* K) : Window K → Prop
  | .plane b => preferred b ∧ ¬ OnMark (point e) b.pt
  | .old _ _ z => z 0 = 0
  | .first _ z => z 0 = 0

def Window.xy : Window K → Fin 2 → K
  | .plane b => b.coord
  | .old _ _ z => z
  | .first _ z => z

def fast : Window K → Expansion K 11
  | .plane b => fastPlane V b
  | .old r i _ => T.old r i
  | .first i _ => T.first i

def slow : Window K → Expansion K 1
  | .plane b => slowPlane V b
  | .old r i _ => V.slow.old r i
  | .first i _ => V.slow.first i

theorem ordinary_cover (R : Fin 3 → K) (n : ¬ OnMark (point e) R) :
    ∃ b : PlanePatch K, Parallel R b.pt ∧ Allowed e (.plane b) := by
  have a : ∃ b : PlanePatch K, Parallel R b.pt ∧ preferred b := by
    by_cases h : R 2 = 0
    · by_cases g : R 0 = 0
      · refine ⟨.center 0,Parallel.of_scale (c:=R 1) ?_,rfl⟩
        funext i
        fin_cases i <;> simp [PlanePatch.pt,LocalDisk.represent,g,h]
      refine ⟨.front (R 1/R 0,0),Parallel.of_scale (c:=R 0) ?_,rfl⟩
      funext i
      fin_cases i <;> simp [PlanePatch.pt,planePoint,h,mul_div_cancel₀ _ g]
    refine ⟨.back ![R 0/R 2,R 1/R 2],Parallel.of_scale (c:=R 2) ?_,trivial⟩
    funext i
    fin_cases i <;> simp [PlanePatch.pt,present,mul_div_cancel₀ _ h]
  obtain ⟨b,l,h⟩ := a
  exact ⟨b,l,h,fun ⟨j,w⟩ => n ⟨j,l.trans (plane_nonzero b) w⟩⟩

theorem regular_both [CharZero K] [IsAlgClosed K] (b : Window K) (p : Allowed e b) :
    Both (fast V b) (slow V b) b.xy := by
  cases b with
  | plane b => exact V.ordinary b p.2
  | old r i z => exact V.old r i p
  | first i z => exact V.first i p

end
end EPI.Incidence.Coble.SpecialNode
