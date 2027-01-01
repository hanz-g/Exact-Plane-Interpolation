import EPIEllipticBinaryRecoverBase

/-! For every positive degree and arbitrary multiplier, the scalar waves classify all the original Fourier solutions. -/
namespace EPI.Elliptic.Binary
noncomputable section
set_option autoImplicit false
open PowerSeries Filter Topology
open scoped LaurentSeries PowerSeries.WithPiTopology Classical
variable {K : Type*} [Field K]
attribute [local instance] discreteK discreteK'
variable {f g : ℤ → PowerSeries K}
local notation "L₀" => LaurentSeries K
variable {t n m : ℕ} {a b : ℤ} {F G : ℤ → PowerSeries K}
variable {h N : ℤ} {R : (LaurentSeries K)ˣ} {A : Fin (n+1) → ℤ → LaurentSeries K}
variable {u v : ℤ → LaurentSeries K} {c : ℤ → ℤ → LaurentSeries K}
open Matrix
variable [CharZero K]


theorem fourier_iff (q : 0 < n) (p : 0 < t) (s : (t:ℤ) = h*n) (e : 2*N = n+h) :
    Automorphic n h N (parameter K) R c ↔
      ∃! A : Fin (n+1) → ℤ → L₀, Base h N R A ∧ pack t A = c := by
  constructor
  · intro a
    choose w r using fun v => (coordinates q p (all_mirror s a v)).exists
    let A := fun i v => w v i
    have k : pack t A = c := funext r
    refine ⟨A,⟨(base_iff p s e).mpr (k.symm ▸ a),k⟩,?_⟩
    exact fun B b => pack_injective n p (b.2.trans k.symm)
  rintro ⟨A,⟨u,rfl⟩,_⟩
  exact u.automorphic p s e

def waves (n : ℕ) (h N : ℤ) (R : L₀ˣ) :
    Submodule L₀ (Fin (n+1) → ℤ → L₀) where
  carrier := {A | Base h N R A}
  zero_mem' := ⟨fun _ _ _ => rfl,fun _ _ => (mul_zero _).symm⟩
  add_mem' := by
    intro A B x y
    exact ⟨fun i v l => by simp only [Pi.add_apply,x.support i v l,y.support i v l,add_zero],
      fun i v => by simp only [Pi.add_apply,x.next,y.next,mul_add]⟩
  smul_mem' := by
    intro a A x
    exact ⟨fun i v l => by simp only [Pi.smul_apply,smul_eq_mul,x.support i v l,mul_zero],
      fun i v => by rw [Pi.smul_apply,Pi.smul_apply,x.next,Pi.smul_apply,Pi.smul_apply,
        smul_eq_mul,smul_eq_mul,mul_left_comm]⟩

end
end EPI.Elliptic.Binary
