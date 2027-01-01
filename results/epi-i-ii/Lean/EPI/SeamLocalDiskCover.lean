import EPI.SeamLocalDiskExtra

/-! The three coordinate charts and the exceptional directions cover the special blowup. -/
namespace EPI.Incidence.Coble.LocalDisk
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.PlaneBlowup EPI.Incidence.Coble.FastSmooth
open EPI.Incidence.Coble.MarkedSlice EPI.Incidence.Coble.MarkedMeet EPI.Incidence.Coble.NodeLocal
open EPI.Incidence.Coble.FastContacts
open EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module Image Bridge EPI.Leading
variable {K L : Type*} [Field K] [Field L] {A B : Type*} [CommRing A] [CommRing B]
variable {e : FieldOfDefinition →+* K} {x₀ : Point K} {F : H 3 K} {G : H 3 L}
variable {π : Place A K L} {u z w : Fin 2 → K} {i : Fin 2} {a b t : K}
variable {p : K × K} {f g : Bin K} {d : ℕ}

variable {W R₀ G₀ : Levels → Bin K} {y : Input → PowerSeries K}
variable {q : Bin (Geometric K)} {v : Ten → Geometric K × Geometric K}
variable {j : Ten} {k : Fin 4} {r : Fin 9}

variable {S : Expansion K 11} {L₀ : Expansion K 1}
variable {g₁ f₁ : Bin (PowerSeries K)} {q₁ : Bin (Geometric K)}
variable {T : FastContacts.Family e v q}

variable {P : Fin 2 → Geometric K} {s : Bin (Geometric K)}
variable {N : SlowContacts.Atlas T s}

inductive PlanePatch (K : Type*) where
  | front (p : K × K)
  | back (z : Fin 2 → K)
  | center (z : Fin 2 → K)

def PlanePatch.pt : PlanePatch K → Fin 3 → K
  | .front p => planePoint p
  | .back z => present z
  | .center z => represent z

def PlanePatch.coord : PlanePatch K → Fin 2 → K
  | .front p => markCoordinate p
  | .back z => z
  | .center z => z

theorem plane_cover (R : Fin 3 → K) : ∃ b : PlanePatch K, Parallel R b.pt := by
  by_cases a : R 0 = 0
  · by_cases c : R 2 = 0
    · refine ⟨.center ![0,0],Parallel.of_scale (c:=R 1) ?_⟩
      funext i
      fin_cases i <;> simp [PlanePatch.pt,represent,c,a]
    refine ⟨.back ![0,R 1 / R 2],Parallel.of_scale (c:=R 2) ?_⟩
    funext i
    fin_cases i <;> simp [PlanePatch.pt,present,a,mul_div_cancel₀ _ c]
  refine ⟨.front (R 1 / R 0,R 2 / R 0),Parallel.of_scale (c:=R 0) ?_⟩
  funext i
  fin_cases i <;> simp [PlanePatch.pt,planePoint,mul_div_cancel₀ _ a]

theorem plane_nonzero (b : PlanePatch K) : b.pt ≠ 0 := by
  intro t
  cases b with
  | front p => exact one_ne_zero (congrFun t 0 : (1:K) = 0)
  | center z => exact one_ne_zero (congrFun t 1 : (1:K) = 0)
  | back z => exact one_ne_zero (congrFun t 2 : (1:K) = 0)

theorem plane_off (R : Fin 3 → K) (h : ¬ OnMark x₀ R) :
    ∃ b : PlanePatch K, Parallel R b.pt ∧ ¬ OnMark x₀ b.pt := by
  obtain ⟨b,k⟩ := plane_cover R
  exact ⟨b,k,fun ⟨i,w⟩ => h ⟨i,k.trans (plane_nonzero b) w⟩⟩

theorem mark_cover [CharZero K] (e : FieldOfDefinition →+* K) (R : Fin 3 → K)
    (t : OnMark (point e) R) :
    ∃ j, Parallel R (planePoint (site (point e) j)) := by
  obtain ⟨n,p⟩ := t
  obtain ⟨i,rfl⟩ := reordered.2 n
  exact ⟨i,p.trans (mark_ne (opens e) (point_solves e) _) (mark_at e i).symm⟩

end
end EPI.Incidence.Coble.LocalDisk
