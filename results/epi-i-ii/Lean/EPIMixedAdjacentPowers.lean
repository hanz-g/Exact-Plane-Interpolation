import EPIMixedRealCentre

/-! Round the fast power on the K·T = 0 line. Two choices suffice. -/
namespace EPI.Mixed
noncomputable section
set_option autoImplicit false
open EPI.Tail Filter Topology

structure Powers where
  a : ℤ
  b : ℤ

def residue (h : ℤ) := 13 + (13*h-13)%38

def lattice (k h : ℤ) : Powers :=
  let i := residue h
  let a := 2*((h-3*i)/38)
  ⟨a, k-11*a-i⟩

theorem lattice_eq (k h : ℤ) :
    let P := lattice k h
    2 ∣ P.a ∧ 13 ≤ k-11*P.a-P.b ∧ k-11*P.a-P.b ≤ 50 ∧
    14*P.a+3*P.b = 3*k-h := by
  simp only [lattice,residue]
  omega

def Data.step (y : Data) (m : ℝ) (j : Bool) : ℤ :=
  ⌈19*y.left m + 7/2⌉ + if j then 1 else 0

def Data.pick (y : Data) (m : ℝ) (j : Bool) : Powers := lattice y.k (y.step m j)

def Data.offset (y : Data) (m : ℝ) (j : Bool) := (y.step m j : ℝ) - 19*y.left m

theorem Data.offset_bounds (y : Data) (m : ℝ) (j : Bool) :
    7/2 ≤ y.offset m j ∧ y.offset m j < 11/2 := by
  have l := Int.le_ceil (19*y.left m + 7/2)
  have u := Int.ceil_lt_add_one (19*y.left m + 7/2)
  cases j <;> simp [offset,step] <;> constructor <;> linarith

theorem Data.step_one (y : Data) (m : ℝ) :
    y.offset m true = y.offset m false + 1 := by simp [offset,step]; ring

def Data.da (y : Data) (m : ℝ) (j : Bool) := ((y.pick m j).a:ℝ) - y.left m
def Data.db (y : Data) (m : ℝ) (j : Bool) := ((y.pick m j).b:ℝ) - y.right m

theorem Data.offset_eq (y : Data) (m : ℝ) (j : Bool) :
    -(14*y.da m j + 3*y.db m j) = y.offset m j := by
  have e : 14*((y.pick m j).a:ℝ) + 3*(y.pick m j).b = 3*y.k - (y.step m j:ℝ) := by
    exact_mod_cast (lattice_eq y.k (y.step m j)).2.2.2
  unfold da db right offset
  linarith

theorem Data.bounded (y : Data) (m : ℝ) (j : Bool) :
    |y.da m j| ≤ 8 ∧ |y.db m j| ≤ 40 := by
  obtain ⟨_,l,u,_⟩ := lattice_eq y.k (y.step m j)
  have e : 13 ≤ -(11*y.da m j+y.db m j) ∧ -(11*y.da m j+y.db m j) ≤ 50 := by
    rw [show -(11*y.da m j+y.db m j) =
      (y.k:ℝ)-11*(y.pick m j).a-(y.pick m j).b by unfold da db right; ring]
    exact_mod_cast And.intro l u
  have g := y.offset_bounds m j
  rw [← y.offset_eq] at g
  rw [abs_le,abs_le]
  constructor <;> constructor <;> linarith

end
end EPI.Mixed
