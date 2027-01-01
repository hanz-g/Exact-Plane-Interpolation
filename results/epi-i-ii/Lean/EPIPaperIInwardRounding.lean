import EPIPaperIShiftContact

/-! Inward rounding at degree t leaves strictly positive expected dimension, independently of the number of points. -/
namespace EPI.Directional
open BiranII EPIShared.ActualAtSitesMatrix Filter Topology
noncomputable section
set_option autoImplicit false
variable {ι : Type*} [Fintype ι] {K L : Type*} [Field K] [Field L] {p : ι → K × K}
  {m b : ι → ℕ} {d t k : ℕ} {w y : ι → ℝ} {ε : ℝ → ℝ}

def inward (w : ι → ℝ) (t : ℕ) (i : ι) := ⌊(t:ℝ)*w i⌋₊-1

def Inward (w : ι → ℝ) (t : ℕ) (m : ι → ℕ) : Prop :=
  ∀ i, 0 < m i ∧ (m i:ℝ) + 1 ≤ (t:ℝ)*w i ∧ (t:ℝ)*w i ≤ (m i:ℝ) + 2

theorem inward_eventually (hw : ∀ i, 0 < w i) :
    ∀ᶠ t : ℕ in atTop, Inward w t (inward w t) := by
  unfold Inward
  apply eventually_all.mpr
  intro i
  have l : Tendsto (fun t : ℕ => (t:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [l.eventually (eventually_ge_atTop (2 / w i))] with t ht
  have a := (div_le_iff₀ (hw i)).mp ht
  have c : 2 ≤ ⌊(t:ℝ)*w i⌋₊ := Nat.le_floor (by push_cast;exact a)
  unfold inward
  refine ⟨by omega,?_⟩
  rw [Nat.cast_sub (by omega : 1 ≤ ⌊(t:ℝ)*w i⌋₊),Nat.cast_one]
  have f := Nat.floor_le (show 0 ≤ (t:ℝ)*w i by linarith)
  have g := Nat.lt_floor_add_one ((t:ℝ)*w i)
  constructor <;> linarith

theorem Inward.surplus (a : Inward w t m) (s : radius w = 1) :
    jetLength m < tri (t+1) := by
  have u := (radius_sq w).symm.trans (congrArg (fun x : ℝ => x^2) s)
  have l : (∑ i, (m i:ℝ) * (m i+1)) ≤ (t:ℝ)^2 := by
    calc
      _ ≤ ∑ i, ((t:ℝ)*w i)^2 := Finset.sum_le_sum fun i _ => by
        have v := (a i).2.1
        rw [sq]
        exact mul_le_mul (by linarith) v (by positivity) (by linarith)
      _ = _ := by simp only [mul_pow,← Finset.mul_sum,u,one_pow,mul_one]
  suffices g : 2 * jetLength m < 2 * tri (t+1) by omega
  rw [jet_double,tri_double]
  have h : (∑ i, m i*(m i+1)) ≤ t^2 := by exact_mod_cast l
  nlinarith

theorem Inward.translate (a : Inward w t m) (b : ι → ℕ) :
    radius (realOrders (m+b) - (t:ℝ) • w) ≤ radius (fun i => (b i:ℝ)+2) := by
  apply le_of_sq_le_sq _ (radius_nonneg _)
  rw [radius_sq,radius_sq]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [sq_le_sq,abs_of_nonneg (by positivity : 0 ≤ (b i:ℝ)+2)]
  simp only [Pi.sub_apply,realOrders,Pi.add_apply,Nat.cast_add,Pi.smul_apply,smul_eq_mul]
  obtain ⟨_,l,r⟩ := a i
  exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α:=ℝ) (b i)],by linarith⟩

end
end EPI.Directional
