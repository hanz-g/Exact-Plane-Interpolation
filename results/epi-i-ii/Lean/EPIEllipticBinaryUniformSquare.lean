import EPIEllipticSlowInterval
import EPIEllipticBinaryFixedDirection

/-! Throughout the cone of Proposition 5.1 every even square used for interpolation is nonresonant. -/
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

open EPI.Tail (r)

def StrongInterval (D : Coble.Div) (m : ℝ) : Prop :=
  ∀ (σ : Fin 9 → Fin 9) (n : ℕ), (n:ℝ) ≤ 0.095*m → scalar D n σ ^ 2 ≠ 1

theorem strong_interval : ConeEventually StrongInterval r (fun _ => 1) := by
  apply cone_of_sequences
  intro D m h
  obtain ⟨v,hv⟩ := model_expands
  filter_upwards [uniform_growth h hv 0] with i a
  intro σ n l e
  have z := a σ n (by simpa only [Int.cast_natCast] using l)
  rw [map_zero,mul_zero,add_zero] at z
  have w := norm_eq v (b:=1) (e.trans (one_pow _).symm)
  rw [map_one] at w
  exact z.ne w.symm

theorem StrongInterval.regular {m : ℝ} (x : StrongInterval D m) (a : (n:ℝ) ≤ 0.095*m) :
    RegularPeriod s n := by
  intro _
  rw [← map_pow]
  exact fun w => x s.label n a (s.base.injective (w.trans (map_one s.base).symm))

end
end EPI.Elliptic.Binary
