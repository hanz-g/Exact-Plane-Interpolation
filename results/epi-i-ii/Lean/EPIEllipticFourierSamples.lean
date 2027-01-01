import EPIEllipticPeriodTranslations

/-! An automorphic expansion is determined by its coefficients in the half-open domain. -/
namespace EPI.Elliptic
noncomputable section
set_option autoImplicit false
open Finset

variable {n d e j : ℕ} {h N v u : ℤ} {l : ℕ → ℤ}

open scoped Classical
variable {K : Type*} [Field K] {L T : Kˣ} {x y : ℤ}

variable {c a : ℤ → ℤ → K}

theorem Normalized.abs (g : Normalized n h N L c) (v d : ℤ) :
    c v d.natAbs = c v d := by
  rw [Int.natCast_natAbs]
  rcases le_total 0 d with r|r
  · rw [abs_of_nonneg r]
  rw [abs_of_nonpos r,g.swap]

theorem even_abs {x d : ℤ} : Even (x-(d.natAbs:ℤ)) ↔ Even (x-d) := by
  rw [Int.natCast_natAbs,Int.even_iff,Int.even_iff]
  rcases le_total 0 d with r|r
  · rw [abs_of_nonneg r]
  rw [abs_of_nonpos r]
  omega

def sample (n : ℕ) (N : ℤ) (l : ℕ → ℤ) : (ℤ → ℤ → K) →ₗ[K] (Index n l → K) where
  toFun c t := c (freq N l t.1 t.2) t.1.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem Normalized.value (g : Normalized n h N L c) (b : Balanced n h l)
    (r : Index n l) (t : Labels h N r u e) :
    c u e = (L.val ^ ((u-freq N l r.1 r.2)/h))*sample n N l c r :=
  g.ratio b.height t

theorem Normalized.ext (g : Normalized n h N L c) (s : Normalized n h N L a)
    (b : Balanced n h l) (p : 2*N = n+h) (m : 0 < n)
    (z : sample n N l c = sample n N l a) : c = a := by
  funext u d
  by_cases t : Even (u+N-d)
  · obtain ⟨r,w,_⟩ := unique_column b p m (even_abs.mpr t)
    rw [← g.abs u d,← s.abs u d,g.value b r w,s.value b r w,z]
  rw [g.parity u d t,s.parity u d t]

end
end EPI.Elliptic
