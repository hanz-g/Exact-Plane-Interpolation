import EPI.AdjointSocle

/-! Linear forms act on successive pieces of the filtered pair. Work directly
with representatives. All kernel and nonzero-class tests are submodule memberships. -/
namespace EPI.Adjoint
open BiranII Module LinearMap EPIOneMarkedRees EPI.Leading EPI.PolynomialJet MvPolynomial
noncomputable section
set_option autoImplicit false

variable {K : Type*} [Field K] {n k m d r : ℕ} {f g u v : R K}

abbrev Small (l : R K) := l.totalDegree ≤ 1

theorem small_one (K : Type*) [Field K] : Small (1 : R K) := by simp [Small]

theorem small_x (K : Type*) [Field K] (i : Fin 2) : Small (X i : R K) := by simp [Small]

def motion (a b : R K) (t : K) := a + C t * b

theorem small_motion (a : Small f) (b : Small g) (t : K) : Small (motion f g t) := by
  apply (totalDegree_add ..).trans
  apply max_le a
  exact (totalDegree_mul ..).trans (by simpa using b)

theorem raise (a : Small f) (b : u ∈ cut K n) : f*u ∈ cut K (n+1) := by
  rw [mem_cut] at b
  rcases b with rfl|b
  · simp
  exact mem_cut.mpr (.inr (lt_of_le_of_lt (totalDegree_mul ..)
    (by unfold Small at a; omega)))

variable (f g)

theorem act {l : R K} (a : Small l) (b : u ∈ pair f g n) : l*u ∈ pair f g (n+1) := by
  obtain ⟨x,y,j,k,rfl⟩ := mem_pair.mp b
  refine mem_pair.mpr ⟨l*x,l*y,?_,?_,by ring⟩
  · by_cases e : n ≤ f.totalDegree
    · rw [Nat.sub_eq_zero_of_le e,cut_zero,Submodule.mem_bot] at j
      simp [j]
    · exact extend (show n-f.totalDegree+1 ≤ n+1-f.totalDegree by omega) (raise a j)
  · by_cases e : n ≤ g.totalDegree
    · rw [Nat.sub_eq_zero_of_le e,cut_zero,Submodule.mem_bot] at k
      simp [k]
    · exact extend (show n-g.totalDegree+1 ≤ n+1-g.totalDegree by omega) (raise a k)

def Killed (n : ℕ) (l u : R K) := l*u ∈ pair f g (n+1)
def Live (n : ℕ) (u : R K) := u ∈ cut K n ∧ u ∉ pair f g n

theorem transport {l : R K} (a : Small l) (e : Killed f g n v u) :
    Killed f g (n+1) v (l*u) := by
  unfold Killed
  rw [mul_left_comm]
  exact act f g a e

end
end EPI.Adjoint
