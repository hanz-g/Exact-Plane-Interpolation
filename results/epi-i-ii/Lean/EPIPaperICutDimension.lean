import EPIPaperICentralSymbolEmbedding

/-! Upper bounds for all the symbol dimensions, in particular for
the loss at the predecessor. No finiteness hypothesis is needed. -/
namespace EPI.Incidence.Coble.TwoWeights
open EPI.Incidence.Coble.Normal FastCurve PowerSeries Module
noncomputable section
set_option autoImplicit false
universe u v w
variable {K : Type u} [Field K]
open Marked hiding X
open BiranII EPIOneMarkedRees EPI.PolynomialJet EPIShared.ActualAtSitesMatrix
open Image Bridge Smoothing Seam MarkedSlice IntegralSpecialization
variable {D : Div} {v : Ten → K × K} {b : Ten → PowerSeries K × PowerSeries K}
variable {x y g : coeffRing K} {q p a c w : ℕ}
variable {f s r : R K}
open EPIPaperI.ActualInitialWeightIdeals


attribute [local instance 2100] Field.toCommRing
open MvPolynomial hiding X C constantCoeff
variable {d n j m : ℕ}

open PlaneBlowup
variable {A : Div}

namespace MarkedCharts
variable (M : MarkedCharts v b A x q) (l : Ten) (i : Fin 2)

variable [Infinite K]
theorem cut_dimension (M : MarkedCharts v b A x q) (D : Div) (y : coeffRing K)
    (p a c w : ℕ) (hq : 0 < q) :
    finrank K (symbols D b x y q p a c w) ≤ finrank K (M.cut D y p a c (w/q)) := by
  let L : symbols D b x y q p a c w →ₗ[K] M.cut D y p a c (w/q) :=
    (centralRead M.curve.nz hq).codRestrict _ fun u =>
      M.read_mem hq (symbol_witness u).choose_spec.1 (symbol_witness u).choose_spec.2.1
  have inj : Function.Injective L :=
    fun _ _ e => centralRead_injective M.curve.nz hq (congrArg Subtype.val e)
  exact LinearMap.finrank_le_finrank_of_injective inj

theorem previous_dimension (M : MarkedCharts v b A x q) (D : Div) (y : coeffRing K)
    (p c : ℕ) (hq : 0 < q) (ha : 0 < a) :
    finrank K (symbols D b x y q p a c (q*a-1)) ≤ finrank K (M.cut D y p a c (a-1)) := by
  have l : (q*a-1)/q = a-1 := by
    apply Nat.div_eq_of_lt_le
    · rw [Nat.mul_comm,Nat.mul_sub,Nat.mul_one]
      omega
    · rw [Nat.sub_add_cancel ha,Nat.mul_comm]
      exact Nat.sub_lt (Nat.mul_pos ha hq) Nat.one_pos
  have e := M.cut_dimension D y p a c (q*a-1) hq
  rwa [l] at e

theorem predecessor (M : MarkedCharts v b A x q) (hq : 0 < q) (ha : 0 < a)
    (e : M.cut D y p a c (a-1) = ⊥) :
    symbols D b x y q p a c (q*a-1) = ⊥ := by
  have t := M.previous_dimension D y p c hq ha
  rw [e,finrank_bot] at t
  exact Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero t)

end MarkedCharts

end
end EPI.Incidence.Coble.TwoWeights
