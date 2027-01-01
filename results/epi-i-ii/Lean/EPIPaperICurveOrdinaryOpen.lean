import EPIPaperIOrdinaryArc
import EPIPaperIOrdinaryFamily

/-! One principal open for all the prescribed subspaces and jet lengths on the prime curve. It avoids the marking by separating values of the transverse equation. -/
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

theorem avoids [IsAlgClosed K] (pf : Prime f) (m : MarkedMeet.Crossing v f s P)
    (T : Finset K) (h : res f g ≠ 0) :
    ∃ Q : Fin 2 → K, eval Q f = 0 ∧ eval Q g ≠ 0 ∧
      (∀ i, Q ≠ markCoordinate (v i)) ∧ Q ≠ P ∧ eval Q s ∉ T := by
  classical
  let t := fun i => eval (markCoordinate (v i)) s
  obtain ⟨Q,a,b,c⟩ := exists_point_ne pf h (jac_nonzero m)
    (insert (eval P s) (Finset.univ.image t ∪ T))
  simp only [Finset.mem_insert,Finset.mem_union,not_or] at c
  refine ⟨Q,a,b,?_,fun e => c.1 (by rw [e]),c.2.2⟩
  intro i e
  exact c.2.1 (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,by rw [e]⟩)

variable {ι : Type*} [Fintype ι] (U : ι → Submodule K (Coord f))
    [∀ i, FiniteDimensional K (U i)]

theorem curve_open [IsAlgClosed K] [CharZero K] (pf : Prime f)
    (m : MarkedMeet.Crossing v f s P) :
    ∃ g : Forms K, res f g ≠ 0 ∧ ∀ Q : Fin 2 → K,
      (∀ i, Q ≠ markCoordinate (v i)) → eval Q f = 0 → eval Q g ≠ 0 →
      ∃ ρ : Coord f →ₐ[K] PowerSeries K, AtPoint ρ Q ∧ Function.Injective ρ ∧
      ρ (res f s) = PowerSeries.X + PowerSeries.C (eval Q s) ∧
      ∀ i n, finrank K ((U i).map (sectionJets ρ n)) = min (finrank K (U i)) n := by
  have := coord_domain pf
  obtain ⟨b,hb,z⟩ := family_open (tangentMap f) U
  obtain ⟨g,r⟩ := Ideal.Quotient.mkₐ_surjective K (ideal f) b
  change res f g = b at r
  subst b
  refine ⟨jac f s * g,by rw [map_mul];exact mul_ne_zero (jac_nonzero m) hb,?_⟩
  intro Q out a y
  rw [map_mul,mul_ne_zero_iff] at y
  obtain ⟨ρ,c,p,i⟩ := integral_slow_parameter pf out a y.1
  have u : PowerSeries.constantCoeff (ρ (res f g)) ≠ 0 := by
    rw [c]
    exact y.2
  exact ⟨ρ,c,i.faithful,p,fun j n => (z ρ i u j).all_lengths n⟩

end
end EPI.MovingZero
