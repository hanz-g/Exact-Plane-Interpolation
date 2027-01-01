import EPIEllipticFourierNormalization

/-! Extend any list of column coefficients using the two Tate translations. -/
namespace EPI.Elliptic
noncomputable section
set_option autoImplicit false
open Finset

variable {n d e j : ℕ} {h N v u : ℤ} {l : ℕ → ℤ}

open scoped Classical
variable {K : Type*} [Field K] {L T : Kˣ} {x y : ℤ}

variable {c : ℤ → ℤ → K} {P R : Kˣ}

theorem orbit_shift (v h d : ℤ) (n : ℕ) :
    Orbit n h v d.natAbs (v+h) (d+n).natAbs := by
  apply Translated.orbit
  rcases le_total 0 d with g|g
  · refine ⟨1,0,by ring,Or.inl ?_⟩
    rw [Int.natAbs_of_nonneg (by omega),Int.natAbs_of_nonneg g]
    ring
  refine ⟨0,1,by ring,?_⟩
  simp only [Int.natCast_natAbs,abs_of_nonpos g,zero_sub,neg_mul,one_mul]
  rcases le_total 0 (d+n:ℤ) with s|s
  · exact Or.inr (by rw [abs_of_nonneg s]; omega)
  exact Or.inl (by rw [abs_of_nonpos s]; omega)

def raised (n : ℕ) (h N : ℤ) (l : ℕ → ℤ) (L : Kˣ)
    (a : Index n l → K) (u d : ℤ) : K :=
  ∑ r : Index n l, if Labels h N r u d.natAbs then
    L.val^((u-freq N l r.1 r.2)/h)*a r else 0

theorem raised_at (b : Balanced n h l) (L : Kˣ) (a : Index n l → K) (r : Index n l)
    {d : ℤ} (o : Labels h N r u d.natAbs) :
    raised n h N l L a u d = L.val^((u-freq N l r.1 r.2)/h)*a r := by
  rw [raised,sum_eq_single r,ite_eq_left o]
  · intro i _ ne
    exact ite_eq_right (fun w => ne (label_unique b i r w o))
  simp

theorem raised_sample (b : Balanced n h l) (N : ℤ) (L : Kˣ) (a : Index n l → K) :
    sample n N l (raised n h N l L a) = a := by
  funext r
  have o : Labels h N r (freq N l r.1 r.2) (r.1.val:ℤ).natAbs := by
    rw [Int.natAbs_natCast]; exact Orbit.refl _ _ _ _
  change raised _ _ _ _ _ _ _ _ = _
  rw [raised_at b _ _ _ o,sub_self,Int.zero_ediv,zpow_zero,one_mul]

end
end EPI.Elliptic
