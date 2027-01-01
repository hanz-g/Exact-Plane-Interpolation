import EPI.QuartetActual

/-! Stationary and moving labels are separated as formal points when
their centers are separated on the chart and each quartet is general. -/
namespace EPI.Quartet
open EPIOneMarkedRees EPI.PolynomialJet EPI.MarkedCenter EPI.PlaneLine BiranII
open MvPolynomial Module
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {a b c d : K × K} {m : ℕ} {f g : R K}

open EPI.Leading EPI.Collision LinearMap Filter
namespace Cluster
variable {A X V I J : Type*} [CommRing A] [Algebra K A] [CharZero K]
  [AddCommGroup V] [Module K V]
  (T₀ : Frame K A) (ev : X → A →ₐ[K] K) (D : V →ₗ[K] A)
  (u : J ⊕ I → X) (n : J → ℕ) (q : I → Cluster K)
  (r : ∀ i, Motion (q i)) (s : I → Scale K)

abbrev Labels (J I : Type*) := J ⊕ I × Fin 4

def center : Labels J I → J ⊕ I
  | .inl j => .inl j
  | .inr (i,_) => .inr i

def arcs : Labels J I → A →ₐ[K] PowerSeries K
  | .inl j => still (ev (u (.inl j)))
  | .inr (i,k) => (s i).move T₀ (ev (u (.inr i))) ((r i).points k)

theorem arcs_zero (l : Labels J I) (a : A) :
    PowerSeries.coeff 0 (arcs T₀ ev u q r s l a) = ev (u (center l)) a := by
  rcases l with j|⟨i,k⟩
  · change PowerSeries.coeff 0 (PowerSeries.C _) = _
    rw [PowerSeries.coeff_C,ite_eq_left rfl]
    rfl
  · exact Scale.move_zero _ _ _ _ _

theorem arcs_injective (e : Function.Injective (ev ∘ u)) :
    Function.Injective (arcs T₀ ev u q r s) := by
  intro x y h
  have hxy : center x = center y := by
    apply e
    ext a : 1
    change ev (u (center x)) a = ev (u (center y)) a
    rw [← arcs_zero T₀ ev u q r s,← arcs_zero T₀ ev u q r s,h]
  rcases x with j|⟨i,k⟩ <;> rcases y with j'|⟨i',k'⟩ <;> simp [center] at hxy
  · rw [hxy]
  · subst i'
    have w := (s i).move_injective T₀ (ev (u (.inr i))) (a₁:=(r i).points k)
      (a₂:=(r i).points k') h
    rw [show k = k' from (r i).general.injective w]

end Cluster

end
end EPI.Quartet
