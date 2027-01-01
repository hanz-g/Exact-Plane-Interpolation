import EPI.AdjointCancel

/-! The radical ideal of the multiplication pairing defined by a linear
functional on the polynomial ring. -/
namespace EPI.Adjoint
open BiranII Module LinearMap EPIOneMarkedRees EPI.Leading EPI.PolynomialJet MvPolynomial
noncomputable section
set_option autoImplicit false

variable {K : Type*} [Field K] {n k m d r : ℕ} {f g u v : R K}

variable (φ : R K →ₗ[K] K)

def radical : Ideal (R K) where
  carrier := {u | ∀ v, φ (u*v) = 0}
  zero_mem' v := by simp
  add_mem' := by
    intro x y a b v
    rw [add_mul,map_add,a v,b v,zero_add]
  smul_mem' := by
    intro x y a v
    change φ (x*y*v) = 0
    rw [mul_comm x,mul_assoc]
    exact a _

theorem mem_radical : u ∈ radical φ ↔ ∀ v, φ (u*v) = 0 := Iff.rfl

theorem vanishes (h : u ∈ radical φ) : φ u = 0 := by
  simpa using (mem_radical φ).mp h 1

theorem included (A : Ideal (R K)) (h : ∀ u ∈ A, φ u = 0) : A ≤ radical φ :=
  fun _ x y => h _ (Ideal.mul_mem_right y _ x)

theorem nonunit (e : φ ≠ 0) (a : f ∈ radical φ) : ¬ IsUnit f := by
  intro h
  apply e
  apply LinearMap.ext
  intro y
  exact vanishes φ (Ideal.mem_of_dvd _ (h.dvd : f ∣ y) a)

theorem positive (e : φ ≠ 0) (a : f ∈ radical φ) (h : f ≠ 0) : 1 ≤ f.totalDegree :=
  Nat.pos_of_ne_zero fun z => nonunit φ e a (constant_unit h z)

def residual (u : R K) : R K →ₗ[K] K := φ.comp (LinearMap.mulLeft K u)

theorem residual_nonzero (e : u ∉ radical φ) : residual φ u ≠ 0 := by
  intro h
  exact e fun v => LinearMap.congr_fun h v

theorem residual_mem : f ∈ radical (residual φ u) ↔ u*f ∈ radical φ := by
  simp [mem_radical,residual,mul_assoc]

def Minimal (f : R K) : Prop := f ∈ radical φ ∧ f ≠ 0 ∧
  ∀ g ∈ radical φ, g ≠ 0 → f.totalDegree ≤ g.totalDegree

def ZeroBelow (n : ℕ) := ∀ u ∈ cut K n, φ u = 0

end
end EPI.Adjoint
