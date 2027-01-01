import EPIEllipticBinaryOneSided

/-! Cancel the entire determinant power at once. Nothing is divided in a truncated power-series ring. -/
namespace EPI.Elliptic.Binary
noncomputable section
set_option autoImplicit false
open PowerSeries Finset
variable {K : Type*} [Field K] {n : ℕ} {l : ℕ → ℤ}
local notation "B₀" => PowerSeries K
local notation "B₁" => PowerSeries (PowerSeries K)
variable {B V H : PowerSeries (PowerSeries K)} {δ : PowerSeries K} {b : ℕ → PowerSeries K}


theorem adjugate_flat (s : Stair n l) (o : constantCoeff (constantCoeff B) = 0)
    (e : δ ≠ 0) (v : C δ ∣ V)
    (f : ∀ j ≤ n, δ^j * X^(l j).toNat ∣ b j)
    (a : C δ ^ n * H = ∑ j ∈ range (n+1), V^(n-j) * B^j * C (b j)) :
    FlatJet n l (fun i => coeff i H) := by
  classical
  obtain ⟨W,rfl⟩ := v
  have t : ∃ g : ℕ → B₀, ∀ j ≤ n, b j = δ^j * g j ∧ X^(l j).toNat ∣ g j := by
    have w (j : ℕ) : ∃ y : B₀, j ≤ n → b j = δ^j * y ∧ X^(l j).toNat ∣ y := by
      by_cases h : j ≤ n
      · obtain ⟨y,hy⟩ := f j h
        exact ⟨_,fun _ => ⟨hy.trans (mul_assoc _ _ _),dvd_mul_right _ _⟩⟩
      exact ⟨0,fun u => (h u).elim⟩
    choose g hg using w
    exact ⟨g,hg⟩
  obtain ⟨g,y⟩ := t
  have z : H = ∑ j ∈ range (n+1), W^(n-j)*B^j*C (g j) := by
    apply mul_left_cancel₀ (pow_ne_zero n (show (C δ : B₁) ≠ 0 by
      intro h
      have k := congrArg constantCoeff h
      rw [constantCoeff_C,map_zero] at k
      exact e k))
    rw [a,mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have u := Nat.le_of_lt_succ (mem_range.mp hj)
    rw [(y j u).1,map_mul,map_pow,mul_pow,show (C δ : B₁)^n = C δ ^ (n-j) * C δ ^ j
      by rw [← pow_add,Nat.sub_add_cancel u]]
    ring
  rw [z]
  exact one_sided s o ((flat_dvd g).mpr (fun j k => (y j k).2)) W

theorem adjugate_parameter (s : Stair n l) (o : constantCoeff (constantCoeff B) = 0)
    (e : δ ≠ 0) (d : δ ∣ X) (v : C X ∣ V)
    (f : ∀ j ≤ n, X^(j+(l j).toNat) ∣ b j)
    (a : C δ ^ n * H = ∑ j ∈ range (n+1), V^(n-j) * B^j * C (b j)) :
    FlatJet n l (fun i => coeff i H) := by
  apply adjugate_flat s o e ((map_dvd C d).trans v) _ a
  intro j h
  apply dvd_trans _ (f j h)
  rw [pow_add]
  exact mul_dvd_mul (pow_dvd_pow_of_dvd d _) (dvd_refl _)

end
end EPI.Elliptic.Binary
