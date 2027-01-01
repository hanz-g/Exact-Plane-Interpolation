import EPIEllipticNodeWeights
import EPIMixedCurveWindows

/-! Compute the old class of D+xG_f and its node multiplier on the given lattice. -/
namespace EPI.Elliptic
noncomputable section
set_option autoImplicit false
open Finset

open EPI.Incidence EPI.Incidence.Coble EPI.Incidence.Marked
open EPI.Incidence.Image EPI.Incidence.Coble.Cusp
open EPI.Incidence.Coble.Normal
variable {K : Type*} [Field K]

open EPI.Mixed Filter Topology
open EPI.Tail (r α β root_bounds)

def oldClass (D : Coble.Div) : Coble.Div := D + (2*Kdot D) • canonical

def adjusted (D : Coble.Div) : Coble.Div := oldClass (D + (numbers D).x • fast)

theorem first_identity (D : Coble.Div) : (numbers D).x = 2*Kdot D - D.2 0 := by
  change -pair D slow = _
  rw [k_formula]
  simp [pair,slow,systemClass,Ten,Fin.sum_univ_succ]
  ring

theorem adjusted_data (D : Coble.Div) :
    (adjusted D).1 = D.1 - 6*Kdot D + (numbers D).x ∧
    (adjusted D).2 0 = 0 ∧
    ∀ i : Fin 9, (adjusted D).2 i.succ = D.2 i.succ - 2*Kdot D - (numbers D).x := by
  have h : Kdot (D + (numbers D).x • fast) = Kdot D + (numbers D).x * 11 := by
    rw [Kdot,pair_add,pair_scale,show pair fast canonical = 11 by decide +kernel]
    rfl
  rw [adjusted,oldClass,h]
  simp [fast,canonical,systemClass]
  have := first_identity D
  constructor
  · omega
  exact ⟨by omega,fun i => by omega⟩

def scalar (D : Coble.Div) (n : ℤ) (σ : Fin 9 → Fin 9) : Fld :=
  w ^ ((adjusted D).1 - 2*n) * ∏ i, nodeWeight i ^ (adjusted D).2 (σ i).succ

theorem scalar_formula (D : Coble.Div) (n M : ℤ) (σ : Fin 9 → Fin 9) :
    scalar D n σ = w ^ (D.1+4*(numbers D).x-3*M-2*n) *
      ∏ i, nodeWeight i ^ (D.2 (σ i).succ - M) := by
  obtain ⟨a,_,c⟩ := adjusted_data D
  simp only [scalar,a,c]
  exact cancel_common D.1 (Kdot D) (numbers D).x n M (fun i => D.2 (σ i).succ)

end
end EPI.Elliptic
