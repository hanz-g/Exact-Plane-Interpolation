import EPIPaperIScalarActualSimpleMark

/-! A simple factor times a pencil spans the entire hyperplane of sections of a cubic vanishing at the mark. Only dimension and evaluation at the mark enter. -/
namespace EPI.Elliptic.MarkedChart
noncomputable section
set_option autoImplicit false
open Module LinearMap PowerSeries ProductTest
open scoped Pointwise
variable {S : Type*} [Field S]
variable {A B U V : Submodule S (PowerSeries S)} {a b x y : PowerSeries S} {d e : ℕ}
variable {σ : PowerSeries S ≃ₐ[S] PowerSeries S} {t z a' b' : PowerSeries S}

theorem AtOrder.ne_zero (h : AtOrder d a) : a ≠ 0 :=
  fun k => h.strict (by rw [k];exact dvd_zero _)

theorem marked_kernel (e : AtOrder 1 a) (p : finrank S A = 2)
    (q : finrank S B = 3) (j : ∃ z ∈ B, IsUnit z) (h : ∀ v ∈ A, a*v ∈ B)
    (g : x ∈ B) (w : X ∣ x) : ∃ y ∈ A, x = a*y := by
  let f : A →ₗ[S] PowerSeries S := (LinearMap.mul S _ a).comp A.subtype
  have v : Function.Injective f :=
    (mul_right_injective₀ e.ne_zero).comp (Submodule.injective_subtype A)
  have r := (LinearMap.finrank_range_of_inj v).trans p
  have z : LinearMap.range f ≤ cut B 1 := by
    rintro _ ⟨y,rfl⟩
    exact ⟨h y y.property,dvd_mul_of_dvd_left e.dvd _⟩
  let _ : Module.Finite S B := Module.finite_of_finrank_pos (by omega)
  let _ := Module.Finite.of_injective (Submodule.inclusion (cut_le B 1))
    (Submodule.inclusion_injective (cut_le B 1))
  obtain ⟨b,t,u⟩ := j
  have o : finrank S (cut B 1) < finrank S B :=
    Occurs.bound (A:=B) (d:=0) ⟨b,t,order_zero.mpr u⟩
  have l : x ∈ cut B 1 := ⟨g,by rwa [pow_one]⟩
  rw [← Submodule.eq_of_le_of_finrank_le z (by omega)] at l
  obtain ⟨y,k⟩ := l
  exact ⟨y,y.property,k.symm⟩

end
end EPI.Elliptic.MarkedChart
