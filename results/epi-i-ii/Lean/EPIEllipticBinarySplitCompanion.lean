import EPIEllipticBinaryThreePolynomials

/-! A second linear form completing a marked one splits uniquely into a unit and a multiple of the marked form. -/
namespace EPI.Elliptic.Binary
noncomputable section
set_option autoImplicit false
open PowerSeries Filter Topology
open scoped LaurentSeries PowerSeries.WithPiTopology Classical
variable {K : Type*} [Field K]
attribute [local instance] discreteK discreteK'
variable {f g : ℤ → PowerSeries K}
variable {t n m : ℕ}
variable {h N : ℤ} {R : (LaurentSeries K)ˣ} {A : Fin (n+1) → ℤ → LaurentSeries K}
variable {Z : Fin 2 → ℤ → LaurentSeries K}

variable {S : Type*} [Field S]
local notation "B₀" => PowerSeries S
variable {a u v : PowerSeries S} {x y : Rows S n}
variable {M G : PowerSeries (PowerSeries S)} (δ : PowerSeries S) {d : ℕ}


def form (u v : B₀) : Polynomial B₀ := Polynomial.C u + Polynomial.C v * Polynomial.X

theorem split_companion {r w : B₀} (h : constantCoeff v ≠ 0)
    (e : constantCoeff (r*v-w*u) ≠ 0) :
    ∃ (k : B₀ˣ) (δ : B₀), r = k.val + δ*u ∧ w = δ*v ∧
      form r w = Polynomial.C k.val + Polynomial.C δ * form u v := by
  let δ := w * v⁻¹
  have z : w = δ*v := by
    rw [show δ = w*v⁻¹ from rfl,mul_assoc,PowerSeries.inv_mul_cancel _ h,mul_one]
  let k := r-δ*u
  have b : IsUnit k := by
    have y : k*v = r*v-w*u := by
      unfold k
      rw [z]
      ring
    rw [PowerSeries.isUnit_iff_constantCoeff,isUnit_iff_ne_zero]
    rw [← y,map_mul] at e
    exact left_ne_zero_of_mul e
  have f : r = k + δ*u := (sub_add_cancel _ _).symm
  refine ⟨b.unit,δ,f,z,?_⟩
  change form r w = Polynomial.C k + _
  rw [f,z,form,form]
  simp only [map_add,map_mul]
  ring

theorem companion_unique {r w k k' δ δ' : B₀} (h : constantCoeff v ≠ 0)
    (a : r = k+δ*u) (b : w = δ*v) (c : r = k'+δ'*u) (d : w = δ'*v) :
    k = k' ∧ δ = δ' := by
  have y := mul_right_cancel₀ (show v ≠ 0 from fun e => h (by rw [e,map_zero])) (b.symm.trans d)
  subst δ'
  exact ⟨add_right_cancel (a.symm.trans c),rfl⟩

end
end EPI.Elliptic.Binary
