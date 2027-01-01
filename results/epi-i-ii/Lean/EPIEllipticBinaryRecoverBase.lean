import EPIEllipticBinaryReadParity

/-! Fourier translation forces reversal of the scalar coefficients. The full and one-variable equations are equivalent. -/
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


def advance (t : ℕ) (h : ℤ) (R : L₀ˣ) (v : ℤ) (w : Fin (n+1) → L₀)
    (i : Fin (n+1)) :=
  R.val * (parameter K).val ^ ((t:ℤ)*(2*v+h)) * w i.rev

omit [CharZero K] in
theorem advance_apply (p : 0 < t) (e : 2*N = n+h)
    (R : L₀ˣ) (w : Fin (n+1) → L₀) (v d : ℤ) :
    combine t (advance t h R v w) (d+n) =
      R.val * (parameter K).val ^ ((t:ℤ)*(2*d+2*(v+N))) * combine t w d := by
  rw [combine,combine,← Equiv.sum_comp (Fin.revPerm (n:=n+1)),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fin.revPerm_apply,advance,Fin.rev_rev,(paired p i).slide,
    show (t:ℤ)*(2*d+2*(v+N)) = t*(2*v+h) + t*(2*d+n) by linear_combination (t:ℤ)*e,
    zpow_add₀ (parameter K).ne_zero]
  ring

theorem base_iff (p : 0 < t) (s : (t:ℤ) = h*n) (e : 2*N = n+h) :
    Base h N R A ↔ Automorphic n h N (parameter K) R (pack t A) := by
  refine ⟨fun x => x.automorphic p s e,fun a => ⟨?_,?_⟩⟩
  · exact fun i v => forced_parity p (x:=fun j => A j v) (a.parity v) i
  intro i v
  let w := fun j => A j v
  have z : combine t (fun j => A j (v+h)) = combine t (advance t h R v w) := by
    funext d
    obtain ⟨l,rfl⟩ : ∃ l : ℤ, d = l+n := ⟨d-n,by omega⟩
    rw [advance_apply p e]
    exact full_shift s a v l
  have k := congrFun (independent p z) i.rev
  simpa only [advance,w,Fin.rev_rev,s] using k

end
end EPI.Elliptic.Binary
