import EPIEllipticBinarySpanExtension

/-! The explicit detection bound and exact image dimension survive arbitrary field extensions. -/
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
variable [CharZero K]
variable (q : 0 < h) (p : 0 < n) (e : 2*N = n+h)
variable (L P : (PowerSeries K)ˣ)
variable {S : Type*} [Field S] [Algebra (LaurentSeries K) S]
variable {l : ℕ → ℤ}
open LinearMap Module
open scoped TensorProduct

theorem extended_jets (m : ∀ j ≤ n, (h.toNat/2:ℕ) < l j) :
    Function.Injective (readJet l (extendRows S (waveLinear q p e L P))) :=
  extend_injective S (jets_injective q p e L P m)

theorem extended_wave : Function.Injective (extendRows S (waveLinear q p e L P)) := by
  let l : ℕ → ℤ := fun _ => h+1
  have f := extended_jets (S:=S) (l:=l) q p e L P (by intro i _;dsimp [l];omega)
  intro x y b
  apply f
  funext i
  rw [readJet_eq,readJet_eq,b]

theorem extended_dimension :
    2 * finrank S (range (extendRows S (waveLinear q p e L P))) = (n+1)*h.toNat := by
  rw [← (LinearEquiv.ofInjective _ (extended_wave (S:=S) q p e L P)).finrank_eq,
    finrank_baseChange]
  exact (base_dimension q e (point L)).2

end
end EPI.Elliptic.Binary
