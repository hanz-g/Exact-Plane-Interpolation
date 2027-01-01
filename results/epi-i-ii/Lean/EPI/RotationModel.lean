import EPI.RotationRectangle

/-! A common normalized model for all homogeneous orders. Recover monotonicity directly from the four strict pole bounds. -/

namespace EPI.Moment.Rotation
noncomputable section
set_option autoImplicit false
open Finset
open EPI.Tail EPI.Moment.Line

def lengths (b : ℕ) (z : ℚ) (i : ℕ) :=
  ((b:ℤ)-⌊(1/(z:ℝ))*(i+1:ℝ)⌋).toNat

def fastDefect (d m : ℤ) (a b : ℕ) (z : ℚ) := fast d m a (floorSum b z)

/-- All quantities shared by the finite verification and the uniform argument.
In particular the jet lengths and the deficit are computed at the same speed. -/
structure Model (d m : ℤ) where
  a : ℕ
  b : ℕ
  z : ℚ
  parameters : Parameters d m a b z
  μ : ℤ
  P : Fin 3 → ℕ → ℤ
  R : ℕ → ℤ
  parity : μ=0 ∨ μ=1
  poles : (homogeneous d m a b z).Rational μ P R
  ordered : Interlaces a R (Line.level a (Tail.e d m) (total P) (lengths b z))
  value : balance a R (Line.level a (Tail.e d m) (total P) (lengths b z)) = -fastDefect d m a b z

namespace Model

variable {d m : ℤ} (u : Model d m) {i j : ℕ}

def r := homogeneous d m u.a u.b u.z
def δ := fastDefect d m u.a u.b u.z
def q := lengths u.b u.z

theorem nested : Nested u.a u.q := by
  have p : 0 < 1/(u.z:ℝ) := one_div_pos.mpr (by linarith only [u.parameters.range.1])
  intro i j h _
  apply Int.toNat_le_toNat
  exact sub_le_sub_left (Int.floor_mono (mul_le_mul_of_nonneg_left
    (by exact_mod_cast Nat.add_le_add_right h 1) p.le)) _

theorem character : ∃ l s : ℚ, u.r.Characters u.μ u.P u.R l s := by
  obtain ⟨l,s,_,_,_,v⟩ := u.poles 1 zero_lt_one
  exact ⟨l,s,v⟩

theorem compare {x y : ℝ} {k l : ℤ} (p : Strict x k) (q : Strict y l) (w : x ≤ y) :
    k ≤ l := by rw [← p.floor,← q.floor]; exact Int.floor_mono w

theorem center (g : i ≤ j) : u.r.c i ≤ u.r.c j := by unfold Problem.c; gcongr

theorem decreasing : Decreasing u.a u.R := by
  obtain ⟨l,s,_,_,p,_,w⟩ := u.character
  intro i j h k
  exact compare (w j k).2.2.2 (w i (h.trans_lt k)).2.2.2
    (sub_le_sub_left (mul_le_mul_of_nonneg_left (u.center h) p.le) _)

theorem increasing (k : Fin 3) (i j : ℕ) (g : i ≤ j) (t : j < u.a) :
    u.P k i ≤ u.P k j := by
  obtain ⟨l,s,p,_,_,v,w⟩ := u.character
  obtain ⟨a,b,c,_⟩ := w i (g.trans_lt t)
  obtain ⟨x,y,z,_⟩ := w j t
  have h := mul_le_mul_of_nonneg_left (u.center g) p.le
  fin_cases k
  · exact compare a x (add_le_add le_rfl h)
  · exact compare b y (add_le_add le_rfl h)
  exact compare c z (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (u.center g) (sub_nonneg.mpr v.le)))

variable {K : Type*} [Field K] [CharZero K] {b : Fin 3 → K}

def jets (b : Fin 3 → K) (E : ℤ) :=
  taylorJets u.a E (total u.P) u.R (clear u.a u.P b) u.q

theorem rank (v : ∀ i, b i ≠ 0) :
    Function.Injective (u.jets b (Tail.e d m)) ∧
    Function.Surjective (u.jets b (Tail.e d m+1)) ∧
    (Module.finrank K (LinearMap.ker (u.jets b (Tail.e d m+1))):ℤ) = u.a-u.δ := by
  have c := clear_chain v u.increasing
  have g := c.two_tests u.nested u.decreasing u.ordered
  refine ⟨g.1,g.2,?_⟩
  rw [jets,c.gap_formula u.nested u.decreasing u.ordered,sum_gaps]
  rw [show balance u.a u.R (Line.level u.a (Tail.e d m) (total u.P) u.q) = -u.δ from u.value,
    neg_neg]

end Model

end
end EPI.Moment.Rotation
