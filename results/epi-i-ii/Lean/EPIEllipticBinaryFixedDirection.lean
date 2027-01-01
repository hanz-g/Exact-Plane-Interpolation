import EPIEllipticBinarySuffix

/-! The unique distinguished section has an explicit normalization. Absorb its scalar into the base unit. -/
namespace EPI.Elliptic.Binary
noncomputable section
set_option autoImplicit false
open PowerSeries Filter Topology
open scoped LaurentSeries PowerSeries.WithPiTopology Classical
variable {K : Type*} [Field K]
attribute [local instance] discreteK discreteK'
variable {f g : ℤ → PowerSeries K}
local notation "P₀" => PowerSeries K
local notation "L₀" => LaurentSeries K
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

theorem seed_ne_zero (K : Type*) [Field K] (t : ℕ) : seed K t ≠ 0 := by
  intro h
  have a := seed_initial (K:=K) t
  rw [h] at a
  exact neg_ne_zero.mpr one_ne_zero a.symm

omit [CharZero K] in
theorem SectionRule.fix_direction {g : PowerSeries S} (a : SectionRule t Z) (b : Z ≠ 0)
    (P : P₀ˣ) (q : 0 < t) (hg : constantCoeff g ≠ 0) :
    ∃ g' : PowerSeries S, constantCoeff g' ≠ 0 ∧
      ∀ i, extendAt S g ((wave (n:=1) 1 (point P) Z) i) =
        extendAt S g' (markedWave P t i) := by
  obtain ⟨r,e,_⟩ := a.unique
  have hr : r ≠ 0 := fun l => b (by rw [e,l,zero_smul])
  have h : Expansion (n:=1) 1 (point P) Z (fun i => C r * markedWave P t i) := by
    rw [e]
    exact (seed_expansion P q).scale r
  refine ⟨extendAt S g (C r),?_,?_⟩
  · rw [extend_constant,constantCoeff_C]
    exact mul_ne_zero hg ((map_ne_zero_iff _ (algebraMap L₀ S).injective).mpr hr)
  intro i
  rw [← h.eq_wave]
  simp only [extendAt,map_mul,mul_assoc]

end
end EPI.Elliptic.Binary
