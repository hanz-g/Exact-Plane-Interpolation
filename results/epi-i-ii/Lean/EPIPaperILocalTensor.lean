import EPIPaperILocalProduct

/-! Write the symmetric tensor in two local columns, ordered by the number of quotient factors. -/
namespace EPI.MovingZero
noncomputable section
set_option autoImplicit false
open Filter Module LinearMap BiranII
open scoped Polynomial
variable {K : Type*} [Field K] {a e k : ℕ}

namespace Binary
open Polynomial
variable (r : PowerSeries K) (a : ℕ) (T : Submodule K (Binary K))

structure Columns (r : PowerSeries K) (t : K) (A B : Binary K) : Prop where
  first : A.natDegree ≤ 1
  last : B.natDegree ≤ 1
  nz : A ≠ 0
  killed : read r 1 t A = 0
  unit : read r 1 t B = 1

def tensor (A B : Binary K) : (n : ℕ) → (Fin (n+1) → PowerSeries K) → Binary K
  | 0, w => C (w (Fin.last 0))
  | n+1, w => A * tensor A B n (fun i => w i.castSucc) + C (w (Fin.last (n+1))) * B^(n+1)

variable {r a} {A B : Binary K} {t : K}

theorem Columns.degree (g : Columns r t A B) (n : ℕ) (w : Fin (n+1) → PowerSeries K) :
    (tensor A B n w).natDegree ≤ n := by
  induction n with
  | zero => simp [tensor]
  | succ n ih =>
    rw [tensor]
    apply (natDegree_add_le _ _).trans
    refine max_le (natDegree_mul_le.trans ?_) (natDegree_mul_le.trans ?_)
    · have := g.first
      have d := ih (fun i => w i.castSucc)
      omega
    rw [natDegree_C,zero_add]
    exact degree_pow g.last _

theorem Columns.highest (g : Columns r t A B) (n : ℕ) (w : Fin (n+1) → PowerSeries K) :
    read r n t (tensor A B n w) = w (Fin.last n) := by
  cases n with
  | zero => simp [tensor,read_base]
  | succ n =>
    rw [tensor,map_add,read_factor r t g.first (g.degree _ _),g.killed,zero_mul,zero_add,
      read_scalar,read_power _ _ g.last,g.unit,one_pow,mul_one]

theorem Columns.detect (g : Columns r t A B) (w : Fin (a+1) → PowerSeries K)
    (m : tensor A B a w = 0) : w = 0 := by
  induction a with
  | zero =>
    funext i
    rw [show i = Fin.last 0 by apply Fin.ext; simp,← g.highest 0 w,m,map_zero]
    rfl
  | succ n ih =>
    have e : w (Fin.last (n+1)) = 0 := by rw [← g.highest _ w,m,map_zero]
    rw [tensor,e,map_zero,zero_mul,add_zero,mul_eq_zero,or_iff_right g.nz] at m
    have z := ih _ m
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact e
    exact congrFun z j

end Binary

end
end EPI.MovingZero
