import EPI.AsymptoticRounding

/-! The clipped lists and the shifted lists differ by at most two in each coordinate. -/

namespace EPI.Quartet.Asymptotic
open EPI.Quartet.Cluster EPI.Endpoint EPI.Matching BiranII
open Module LinearMap
noncomputable section
set_option autoImplicit false
open EPI.Quartet.Criteria EPI.Collision Filter Topology

variable {K I J : Type*} [Field K]
  (n : J → ℕ) (q : I → Cluster K)

def plain (q : I → Cluster K) := fun i => (q i).orders

def retain (I : Type*) := fun _ : I => true

def close {D : Type*} (x y : D → ℕ) (c : ℕ) : Prop :=
  ∀ i, x i ≤ y i + c ∧ y i ≤ x i + c

theorem changed (X Y : Finset (Odd q)) (S : Finset (Even q)) :
    close (vector n (plain q)) (vector n (orderAt q X Y S)) 1 := by
  rintro (j|⟨i,k⟩)
  · simp [vector]
  · simp only [vector,Sum.elim_inr,plain,orderAt]
    split_ifs <;> fin_cases k <;> simp [tuple,Orders.up,Orders.down] <;> omega

theorem changed_both (w : I → Orders)
    (h : close (vector n (plain q)) (vector n w) 1) :
    close (vector n (plain q)) (vector (above n) (shiftMarks w (retain I))) 2 := by
  intro i
  have e : vector (above n) (shiftMarks w (retain I)) i = vector n w i + 1 := by
    rcases i with j|⟨i,k⟩
    · rfl
    · fin_cases k <;> rfl
  rw [e]
  obtain ⟨x,y⟩ := h i
  omega

theorem transform_error {r : ℝ} (hr : 0 < r) (l : Labels J I) :
    |ray r (vector n (plain q)) l - transform (ray r (totalWeight n q)) l| ≤ 1/r := by
  rcases l with j|⟨i,k⟩
  · simp [ray,vector,totalWeight,transform,hr.le]
  · change |(tuple (q i).orders k:ℝ) / r -
      hadamard (fun t => ((q i).v.w t:ℝ) / r) k| ≤ 1 / r
    rw [scaled _ _ hr,← sub_div,abs_div,abs_of_pos hr]
    exact div_le_div_of_nonneg_right (round_diagram _ _) hr.le

theorem close_error {D : Type*} {x y : D → ℕ} {c : ℕ} (u : close x y c)
    {r : ℝ} (hr : 0 < r) (i : D) :
    |ray r y i - ray r x i| ≤ c / r := by
  simp only [ray,← sub_div,abs_div,abs_of_pos hr]
  apply div_le_div_of_nonneg_right _ hr.le
  have b : (x i : ℝ) ≤ y i + (c:ℝ) := by exact_mod_cast (u i).1
  have t : (y i : ℝ) ≤ x i + (c:ℝ) := by exact_mod_cast (u i).2
  rw [abs_le]
  constructor <;> linarith

end
end EPI.Quartet.Asymptotic
