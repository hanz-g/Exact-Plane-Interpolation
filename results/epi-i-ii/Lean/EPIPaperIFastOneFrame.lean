import EPIPaperIFastReading
import EPIPaperICurveOrdinaryPoint

/-! A single frame at an ordinary binary direction gives the required row for the actual prescribed space. -/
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

open EPI.Incidence.Coble.Germ EPI.Incidence.Coble.Cusp

namespace CentralJets
open MarkedCharts
variable {B T : Div} {z z' : TestRow A → K}

variable {H : Germ.Chart} {k : Ten × Fin 2} {M : Columns K}
  {W : Variables → PowerSeries K} {F : Coker v fast} {G : Coker v slow}


variable (X : Actual v fast f) (Y : Actual v slow s) (D : Div)
  (u : TestRow fast → K) (l : TestRow slow → K)
variable {ef es ts : ℤ} [Infinite K]

open EPI.MovingZero Filter LinearMap
open scoped Polynomial

variable {N : Type*} [AddCommGroup N] [Module K N] [FiniteDimensional K N]
    {L : EPI.MovingZero.Frame K N (Coord f) a}

variable {X D} {e : ℕ} {ρ : Coord f →ₐ[K] PowerSeries K}
    {U : Submodule K (Coord f)} [FiniteDimensional K U]

theorem Reached.choose {π : ker (L.π 0) →ₗ[K] Polynomial K} {y : K}
    (m : Reached X D s q p a c L)
    (b : ordinaryAt (range π) y) (sym : L.SymbolAt π y a)
    (z : Function.Injective π) (v : finrank K (range π) + e ≤ a)
    (ord : min (finrank K U) e ≤ finrank K (U.map (L.jets e))) :
    ∃ u : TestRow fast → K, finrank K (space X D s u q p a c (a-1)) = 0 ∧
      min (finrank K U) e ≤ finrank K (U.map (output X D s u q p a c).mkQ) := by
  have h : e + (a-e) = a := by omega
  have s₀ : L.SymbolAt π y (a-e) :=
    fun w j hj => sym w j (by omega)
  rw [finrank_range_of_inj z] at v
  obtain ⟨t,⟨i,r⟩,u,j,g⟩ := ((L.two_ranks h s₀ b z (by omega) U ord).and m).exists
  rw [ker_eq_bot.mpr i,finrank_bot] at g
  refine ⟨u,Nat.eq_zero_of_le_zero g,?_⟩
  have k := Motion.quotient_dimension U (range (L.π t))
  have l := Motion.quotient_dimension U (output X D s u q p a c)
  have z₀ := Submodule.finrank_mono (inf_le_inf_left U j)
  omega

end CentralJets
end
end EPI.Incidence.Coble.TwoWeights
