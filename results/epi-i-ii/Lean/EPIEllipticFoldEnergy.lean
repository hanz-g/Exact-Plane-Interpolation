import EPIEllipticFoldedOrbit

/-! Folding cannot increase the cost, even for a row above the folded frequency. -/
namespace EPI.Elliptic
noncomputable section
set_option autoImplicit false
open Finset

variable {n d e j : ℕ} {h N v u : ℤ} {l : ℕ → ℤ}

def fibreEnergy (n : ℕ) (N : ℤ) (l : ℕ → ℤ) (e j : ℕ) : ℤ :=
  (e:ℤ)^2 + n*weight N l j

def energy (n : ℕ) (h N : ℤ) (l : ℕ → ℤ) (v : ℤ) (d j : ℕ) : ℤ :=
  n*v^2 + h*fibreEnergy n N l d j

theorem Fold.energy_cases (b : Balanced n h l) (a : d ≤ n) (y : j ≤ n) (z : j ≤ e)
    (m : 0 < n) (f : Fold n d e) :
    (e = d ∧ weight N l j = weight N l d) ∨
      fibreEnergy n N l d d < fibreEnergy n N l e j := by
  have p : (0:ℤ) < n := by omega
  unfold fibreEnergy
  rcases f.gap a with rfl|⟨g,k⟩
  · have := (b.decreases (N:=N) z a).1
    rcases this.eq_or_lt with r|r
    · exact Or.inl ⟨rfl,r.symm⟩
    exact Or.inr (add_lt_add_right (mul_lt_mul_of_pos_left r p) _)
  · have q := (b.decreases (N:=N) a le_rfl).2
    have r := (b.decreases (N:=N) y le_rfl).1
    have t : (2:ℤ)*n-d ≤ e := by omega
    have w : (d:ℤ)^2 + (n:ℤ)*(n-d) < (e:ℤ)^2 := by
      have i : (0:ℤ) < e-d := by omega
      have s := mul_le_mul_of_nonneg_right (show (2:ℤ)*n ≤ e+d by omega) i.le
      have u := mul_le_mul_of_nonneg_left (show (n:ℤ)-d ≤ e-d by omega) p.le
      nlinarith only [s,u,mul_pos p i]
    right
    have v : weight N l d ≤ weight N l j + ((n:ℤ)-d) := by omega
    nlinarith only [w,mul_le_mul_of_nonneg_left v p.le]

theorem Fold.energy (b : Balanced n h l) (a : d ≤ n) (y : j ≤ n) (z : j ≤ e)
    (m : 0 < n) (f : Fold n d e) (N : ℤ) :
    fibreEnergy n N l d d ≤ fibreEnergy n N l e j := by
  rcases f.energy_cases (N:=N) b a y z m with ⟨rfl,g⟩|g
  · simp [fibreEnergy,g]
  · exact g.le

end
end EPI.Elliptic
