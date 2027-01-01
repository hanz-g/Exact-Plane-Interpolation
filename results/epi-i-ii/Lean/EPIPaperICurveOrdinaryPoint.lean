import EPIPaperICurveOrdinaryOpen

/-! A rational point in any additional principal open, simultaneously ordinary for the given systems. The parameter is fixed by the original slow equation. -/
namespace EPI.MovingZero
noncomputable section
set_option autoImplicit false
open Filter Module LinearMap
variable {K : Type*} [Field K] {X : Type*}
  {V : Type*} [AddCommGroup V] [Module K V]
  {W : Type*} [AddCommGroup W] [Module K W]


open BiranII
variable {H : Type*} [AddCommGroup H] [Module K H]
  {J : Type*} [AddCommGroup J] [Module K J] {k e a : ℕ}


open PowerSeries

open MvPolynomial EPI.Incidence.Coble
variable {f s g : Forms K}
    {ρ : Coord f →ₐ[K] PowerSeries K} {Q : Fin 2 → K}


open EPI.Incidence EPI.Incidence.Marked EPI.Incidence.Coble.SmoothingWithArcs
open EPI.Incidence.Coble.MarkedMeet EPI.Incidence.Coble.FastSmooth
open EPIOneMarkedRees EPI.PolynomialJet
variable {v : Ten → K × K} {P : Fin 2 → K}

theorem ordinary_point [IsAlgClosed K] [CharZero K] (pf : Prime f)
    (m : MarkedMeet.Crossing v f s P) (g : Forms K) (ng : res f g ≠ 0) (T : Finset K)
    {ι : Type*} [Fintype ι] (U : ι → Submodule K (Coord f))
    [∀ i, FiniteDimensional K (U i)] :
    ∃ (Q : Fin 2 → K) (ρ : Coord f →ₐ[K] PowerSeries K),
      eval Q f = 0 ∧ eval Q g ≠ 0 ∧ Q ≠ P ∧ (∀ i, Q ≠ markCoordinate (v i)) ∧
      eval Q s ∉ T ∧ AtPoint ρ Q ∧ Function.Injective ρ ∧
      ρ (res f s) = PowerSeries.X + PowerSeries.C (eval Q s) ∧
      ∀ i n, finrank K ((U i).map (sectionJets ρ n)) = min (finrank K (U i)) n := by
  have := coord_domain pf
  obtain ⟨b,hb,z⟩ := curve_open U pf m
  have t : res f (g*b) ≠ 0 := by rw [map_mul]; exact mul_ne_zero ng hb
  obtain ⟨Q,a,y,o,p,c⟩ := avoids pf m T t
  rw [map_mul,mul_ne_zero_iff] at y
  obtain ⟨ρ,l,i,u,h⟩ := z Q o a y.2
  exact ⟨Q,ρ,a,y.1,p,o,c,l,i,u,h⟩

end
end EPI.MovingZero
