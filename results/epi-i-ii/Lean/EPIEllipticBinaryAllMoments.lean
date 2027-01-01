import EPIEllipticBinaryFiniteWeights

/-! Convergence for all positive heights, with any integral unit twist and centre. -/
namespace EPI.Elliptic.Binary
noncomputable section
set_option autoImplicit false
open PowerSeries Filter Topology
open scoped LaurentSeries PowerSeries.WithPiTopology Classical
variable {K : Type*} [Field K]
attribute [local instance] discreteK discreteK'
variable {f g : ℤ → PowerSeries K}
local notation "P₀" => PowerSeries K
variable {t n m : ℕ} {a b : ℤ} {F G : ℤ → PowerSeries K}
variable {h N : ℤ} {R : (LaurentSeries K)ˣ} {A : Fin (n+1) → ℤ → LaurentSeries K}
variable {Z : Fin 2 → ℤ → LaurentSeries K}

variable {L : (PowerSeries K)ˣ}

theorem Base.all_moments (q : 0 < h) (p : 0 < n) (e : 2*N = n+h)
    (a : Base h N (point L) A) (P : P₀ˣ) :
    Expansion N (point P) A (wave N (point P) A) := by
  intro i k
  rw [wave,coeff_mk]
  apply Summable.hasSum
  let x := initial n h N (point L) ⟨A,a⟩
  have b := moment_sum P (regular_decay p N L i h) N k
  apply (finite_weights b (slot q i) (offset x)).congr
  intro d
  rw [mul_assoc,← regular_factor q L x]
  exact congrArg (_ * ·) (congrFun (congrFun (a.coefficient q e) i) d).symm

end
end EPI.Elliptic.Binary
