import EPIEllipticOrbitBijection

/-! Solve both Fourier recurrences, including negative translates, over an arbitrary field. -/
namespace EPI.Elliptic
noncomputable section
set_option autoImplicit false
open Finset

variable {n d e j : ℕ} {h N v u : ℤ} {l : ℕ → ℤ}

open scoped Classical
variable {K : Type*} [Field K] {L T : Kˣ} {x y : ℤ}

def Step (h y : ℤ) (L : Kˣ) (c : ℤ → ℤ → K) : Prop :=
  ∀ v d, c (v+h) (d+y) = L.val * c v d

variable {c : ℤ → ℤ → K}

theorem Step.iterate (g : Step h y L c) (v d a : ℤ) :
    c (v+a*h) (d+a*y) = L.val ^ a * c v d := by
  induction a using Int.inductionOn' (b:=0) with
  | zero => simp
  | succ a _ ih =>
    rw [show v+(a+1)*h = v+a*h+h by ring,show d+(a+1)*y = d+a*y+y by ring,
      g,ih,zpow_add₀ L.ne_zero,zpow_one]
    ring
  | pred a _ ih =>
    have p := zpow_add₀ L.ne_zero 1 (a-1)
    rw [zpow_one,show 1+(a-1) = a by ring] at p
    apply mul_left_cancel₀ L.ne_zero
    rw [← g,show v+(a-1)*h+h = v+a*h by ring,show d+(a-1)*y+y = d+a*y by ring,
      ih,← mul_assoc,← p]

structure Normalized (n : ℕ) (h N : ℤ) (L : Kˣ) (c : ℤ → ℤ → K) : Prop where
  parity : ∀ v d, ¬Even (v+N-d) → c v d = 0
  swap : ∀ v d, c v (-d) = c v d
  step : Step h n L c

theorem Normalized.other (a : Normalized n h N L c) : Step h (-n) L c := by
  intro v d
  rw [← a.swap,show -(d+ -(n:ℤ)) = -d+n by ring,a.step,a.swap]

theorem Normalized.translate (a : Normalized n h N L c) (v d i j : ℤ) :
    c (v+(i+j)*h) (d+(i-j)*n) = L.val ^ (i+j) * c v d := by
  rw [show v+(i+j)*h = v+i*h+j*h by ring,
    show d+(i-j)*n = d+i*n+j*(-n) by ring,a.other.iterate,a.step.iterate,
    zpow_add₀ L.ne_zero]
  ring

theorem Normalized.ratio (a : Normalized n h N L c) (b : 0 < h)
    (g : Orbit n h v d u e) :
    c u e = L.val ^ ((u-v)/h) * c v d := by
  obtain ⟨i,j,rfl,w⟩ := g.translated
  have q := a.translate v d i j
  rw [add_sub_cancel_left,Int.mul_ediv_cancel _ b.ne']
  rcases w with w|w
  · rw [w,q]
  rw [← a.swap,w,q]

end
end EPI.Elliptic
