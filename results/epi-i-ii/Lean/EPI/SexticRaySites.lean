import EPI.SexticJoinDrop

/-! An explicit six-point configuration in characteristic zero. False is
the center of order five and true is the center of order four. -/
namespace EPI.Quartet
open EPIOneMarkedRees EPI.PolynomialJet EPI.MarkedCenter EPI.PlaneLine BiranII
open MvPolynomial Module
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {a b c d : K × K} {m : ℕ} {f g : R K}

open EPI.Leading EPI.Collision LinearMap EPI.Plane EPIShared.ActualAtSitesMatrix
namespace Sextic
variable {p q r : K × K} {i j n : ℕ}

def A (K : Type*) [Field K] : K × K := (0,0)
def B (K : Type*) [Field K] : K × K := (1,0)
def first (K : Type*) [Field K] : K × K := (0,1)
def middle (K : Type*) [Field K] : K × K := (1,1)
def last (K : Type*) [Field K] : K × K := (2,1)

def simple (K : Type*) [Field K] : Fin 4 → K × K :=
  ![first K,atTime (A K) (first K) 2,middle K,last K]

def marks (K : Type*) [Field K] : Fin 4 ⊕ Bool → K × K :=
  Sum.elim (simple K) (fun b => if b then B K else A K)

def weights (i j : ℕ) : Fin 4 ⊕ Bool → ℕ :=
  Sum.elim (fun _ => 1) (fun b => if b then j else i)

def ordinary (K : Type*) [Field K] (d i j : ℕ) :=
  system (weights i j) (marks K) d

instance ordinary_finite (K : Type*) [Field K] (d i j : ℕ) :
    Module.Finite K (ordinary K d i j) :=
  Module.Finite.equiv (systemEquiv _ _ _)

theorem ordinary_iff :
    f ∈ ordinary K n i j ↔ f.totalDegree ≤ n ∧ f ∈ markedIdeal (A K) ^ i ∧
      f ∈ markedIdeal (B K) ^ j ∧ ∀ l, f ∈ markedIdeal (simple K l) := by
  rw [ordinary,mem_system]
  simp only [Sum.forall,marks,weights,Sum.elim_inl,Sum.elim_inr,pow_one,Bool.forall_bool]
  tauto

variable [CharZero K]

theorem area_first (K : Type*) [Field K] : area (A K) (B K) (first K) ≠ 0 := by
  simp [A,B,first,area]

theorem outside (l : Fin 4) : area (A K) (B K) (simple K l) ≠ 0 := by
  fin_cases l <;> norm_num [simple,A,B,first,area,middle,last,atTime]

theorem separated (K : Type*) [Field K] [CharZero K] : Function.Injective (marks K) := by
  intro a b h
  rcases a with a|a <;> rcases b with b|b <;> fin_cases a <;> fin_cases b <;>
    first | rfl | norm_num [marks,simple,A,B,first,middle,last,atTime] at h

end Sextic

end
end EPI.Quartet
