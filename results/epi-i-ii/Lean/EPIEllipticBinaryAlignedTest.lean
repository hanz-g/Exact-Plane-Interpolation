import EPIEllipticBinaryPlainJets

/-! Divisibility of the aligned form over the completed base is a finite coefficient test. -/
namespace EPI.Elliptic.Binary
noncomputable section
set_option autoImplicit false
open PowerSeries Filter Topology
open scoped LaurentSeries PowerSeries.WithPiTopology Classical
variable {K : Type*} [Field K]
attribute [local instance] discreteK discreteK'
variable {f g : ℤ → PowerSeries K}
variable {t n m : ℕ} {a b : ℤ} {F G : ℤ → PowerSeries K}
variable {h N : ℤ} {R : (LaurentSeries K)ˣ} {A : Fin (n+1) → ℤ → LaurentSeries K}
variable {Z : Fin 2 → ℤ → LaurentSeries K}
open LinearMap Module
open scoped TensorProduct
open EPI.Incidence EPI.Incidence.Coble EPI.Incidence.Coble.SmoothingWithArcs
open EPI.Mixed
variable {S : Type*} [Field S] [Algebra (LaurentSeries K) S]
variable {D : Coble.Div} (s : Torus K D)
variable [CharZero K]
variable (p : 0 < n) (q : 0 < (n:ℤ)-2*(numbers D).x)

variable (c : RegularPeriod s n)

variable {a u v : PowerSeries S} {x y : Rows S n} {d : ℕ}

theorem truncated_iff :
    Truncated d a u v x y ↔
      ∀ i : Fin (n+1), ∀ j < d,
        coeff j (y i) = coeff j ((aligned a u v x).coeff i.val) := by
  rw [Truncated,Polynomial.C_dvd_iff_dvd_coeff]
  constructor
  · intro H i j hj
    have l := X_pow_dvd_iff.mp (H i.val) j hj
    rwa [Polynomial.coeff_sub,plain_coeff,map_sub,sub_eq_zero] at l
  intro h i
  rw [Polynomial.coeff_sub]
  by_cases b : i < n+1
  · let t : Fin (n+1) := ⟨i,b⟩
    change X^d ∣ (plain y).coeff t.val - (aligned a u v x).coeff t.val
    rw [plain_coeff,X_pow_dvd_iff]
    intro k hk
    rw [map_sub,sub_eq_zero]
    exact h t k hk
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((plain_degree y).trans_lt (by omega)),
    Polynomial.coeff_eq_zero_of_natDegree_lt ((aligned_degree a u v x).trans_lt (by omega)),sub_zero]
  exact dvd_zero _

end
end EPI.Elliptic.Binary
