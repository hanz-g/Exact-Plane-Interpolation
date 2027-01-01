import EPIPaperIMovingBlowupCoordinates

/-! A single affine blow-up chart detects the full fat point,
even over a nonreduced base. It suffices to work on a neighbourhood
cut out by a denominator invertible along the exceptional divisor. -/
namespace EPI.Incidence.Coble.TwoWeights
noncomputable section
set_option autoImplicit false
open Smoothing hiding ray
open Bridge Seam PlaneBlowup EPIOneMarkedRees EPI.PolynomialJet MvPolynomial
open EPIShared.ActualAtSitesMatrix
variable {A : Type*} [CommRing A] {m : ℕ}

def polarSlot (i : Fin 2) (d : Fin 2 →₀ ℕ) : Fin 2 →₀ ℕ :=
  PolynomialJet.index d.degree (d i.rev)

theorem polarSlot_injective (i : Fin 2) : Function.Injective (polarSlot i) := by
  intro d e h
  have r := congrArg (fun a : Fin 2 →₀ ℕ => a 0) h
  have s := congrArg (fun a : Fin 2 →₀ ℕ => a 1) h
  simp [polarSlot,PolynomialJet.index,degree_eq] at r s
  rw [← index_eta d,← index_eta e]
  congr 1 <;> fin_cases i <;> simp at s <;> omega

theorem polar_coeff (i : Fin 2) (g : Bin A) (d : Fin 2 →₀ ℕ) :
    (polarMap i g).coeff (polarSlot i d) = g.coeff d := by
  conv_lhs => rw [g.as_sum,map_sum,coeff_sum]
  have t (e : Fin 2 →₀ ℕ) (x : A) :
      polarMap i (monomial e x) = monomial (polarSlot i e) x := by
    rw [polar_term,C_mul_X_pow_eq_monomial,← monomial_add_single]
    rfl
  simp only [t,coeff_monomial,(polarSlot_injective i).eq_iff]
  rw [Finset.sum_ite_eq']
  split
  · rfl
  · exact (notMem_support_iff.mp ‹_›).symm

theorem polar_detects (i : Fin 2) (g : Bin A) :
    X 0 ^ m ∣ polarMap i g ↔ ∀ d : Fin 2 →₀ ℕ, d.degree < m → g.coeff d = 0 := by
  constructor
  · rintro ⟨r,h⟩ d hd
    rw [← polar_coeff i,h,X_pow_eq_monomial,coeff_monomial_mul',ite_eq_right]
    intro e
    have u := e 0
    simp [polarSlot,PolynomialJet.index] at u
    omega
  · intro h
    have t := polar_error (m := m) (d := 0) i g (fun e he => zero_dvd_iff.mpr (h e he))
    rw [map_zero,zero_dvd_iff,sub_eq_zero] at t
    exact ⟨_,t⟩

def OnChart (z : A × A) (i : Fin 2) (m : ℕ) (g : Bin A) : Prop :=
  ∃ q : Bin A, IsCoprime (X 0) q ∧ X 0 ^ m ∣ q * moving z i g

theorem onChart_iff (z : A × A) (i : Fin 2) (g : Bin A) :
    OnChart z i m g ↔ X 0 ^ m ∣ moving z i g := by
  constructor
  · rintro ⟨_,b,t⟩
    exact b.pow_left.dvd_of_dvd_mul_left t
  · intro h
    exact ⟨1,isCoprime_one_right,by rwa [one_mul]⟩

theorem tests_on_chart (a : Div) (b : Ten → A × A) (g : Bin A) (i : Ten → Fin 2) :
    Smoothing.tests a b g = 0 ↔ ∀ l : Ten, OnChart (b l) (i l) (ordersOf a l) g := by
  simp only [onChart_iff,moving,RingHom.comp_apply,polar_detects]
  constructor
  · intro h l d hd
    obtain ⟨j,rfl⟩ := slot_exists hd
    exact congrFun h ⟨l,j⟩
  · intro h
    funext j
    exact h j.1 (slot j.2) (by rw [slot_degree]; exact j.2.1.isLt)

end
end EPI.Incidence.Coble.TwoWeights
