import EPIPaperIExceptionalShiftDivisibility

/-! Concrete symbol bounds on one curve. Only finite-degree plane
representatives are used. On every ordinary blowup chart their
translated coefficients have the prescribed exceptional divisor. -/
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

def regularRows (M : MarkedCharts v b A x q) (D : Div) (m : ℕ) :
    Submodule K (Fin (m+1) → Coord (fibre K x)) :=
  ⨅ (l : Ten) (i : Fin 2), Submodule.comap (M.transfer l i m)
    ((filtered (fun _ => Ideal.span ({axis b A x l i (ordersOf D l)} :
      Set (localRing b A x l i))) m).restrictScalars K)

def cut (M : MarkedCharts v b A x q) (D : Div) (y : coeffRing K) (p a c m : ℕ) :
    Submodule K (Fin (m+1) → Coord (fibre K x)) :=
  boundedFamily (fibre K x) D.1.toNat x.totalDegree m ⊓
    (filtered (profileIdeals (res (fibre K x) (fibre K y)) q p a c) m).restrictScalars K ⊓
    M.regularRows D m

instance finite_cut (M : MarkedCharts v b A x q) (D : Div) (y : coeffRing K) (p a c m : ℕ) :
    FiniteDimensional K (M.cut D y p a c m) := by
  have e : M.cut D y p a c m ≤ boundedFamily (fibre K x) D.1.toNat x.totalDegree m :=
    inf_le_left.trans inf_le_left
  exact FiniteDimensional.of_injective (Submodule.inclusion e) (Submodule.inclusion_injective e)

theorem mem_cut {u : Fin (m+1) → Coord (fibre K x)} :
    u ∈ M.cut D y p a c m ↔
      (u ∈ boundedFamily (fibre K x) D.1.toNat x.totalDegree m ∧
        u ∈ filtered (profileIdeals (res (fibre K x) (fibre K y)) q p a c) m) ∧
      ∀ l i j, axis b A x l i (ordersOf D l) ∣ M.transfer l i m u j := by
  rw [cut,Submodule.mem_inf,Submodule.mem_inf,regularRows]
  refine and_congr Iff.rfl ?_
  simp only [Submodule.mem_iInf]
  exact ⟨fun h l i j => Ideal.mem_span_singleton.mp (h l i j),
    fun h l i j => Ideal.mem_span_singleton.mpr (h l i j)⟩

theorem read_mem [Infinite K] (hq : 0 < q) (e : truncated D b w g)
    (h : g ∈ allowed x y (tau K) q p a c w) :
    (planeChart M.curve.nz).read hq (allowed_le _ _ _ _ _ _ _ _ h) ∈
      M.cut D y p a c (w/q) := by
  have t := allowed_le _ _ _ _ _ _ _ _ h
  refine M.mem_cut.mpr ⟨⟨bounded_read hq M.curve.nz M.degree e.degree t,?_⟩,fun l i j =>
    M.divisible l i hq e t j⟩
  exact ((planeChart M.curve.nz).read_flag hq t y p a c).mpr h

end MarkedCharts

end
end EPI.Incidence.Coble.TwoWeights
