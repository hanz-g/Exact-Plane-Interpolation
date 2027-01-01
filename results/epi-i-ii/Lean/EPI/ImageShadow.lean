import EPI.ImageHilbert

/-! A point off the ten marks admits a plane form which vanishes on all branches and is nonzero at the point. -/
namespace EPI.Incidence.Image
noncomputable section
set_option autoImplicit false
open MvPolynomial Finset Module

variable {K : Type*} [Field K] {n : ℕ} {x : Point K} {P : Fin 3 → K}

/-- Vanishing of every two-row minor, without choosing affine coordinates. -/
def Parallel (a b : Fin n → K) : Prop := ∀ i j, a i * b j = a j * b i

theorem Parallel.scale {a b : Fin n → K} (e : Parallel a b) (p : b ≠ 0) :
    ∃ c : K, a = c • b := by
  obtain ⟨j,h⟩ := Function.ne_iff.mp p
  refine ⟨a j / b j,?_⟩
  funext i
  rw [Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div,eq_div_iff h]
  exact e i j

theorem Parallel.of_scale {a b : Fin n → K} {c : K} (v : a = c • b) :
    Parallel a b := by
  rw [v]
  intro i j
  simp only [Pi.smul_apply,smul_eq_mul]
  ring

theorem Parallel.symm {a b : Fin n → K} (e : Parallel a b) : Parallel b a := by
  intro i j
  rw [mul_comm,e,mul_comm]

def OnMark (x : Point K) (P : Fin 3 → K) : Prop :=
  ∃ i : Node, Parallel P (atPair x (branch x (i,false)))

theorem separate_linear {Q : Fin 3 → K} (a : ¬ Parallel P Q) :
    ∃ f : H 3 K, f.IsHomogeneous 1 ∧ eval Q f = 0 ∧ eval P f ≠ 0 := by
  unfold Parallel at a
  push Not at a
  obtain ⟨i,j,u⟩ := a
  exact ⟨X i*C (Q j)-X j*C (Q i),
    by rw [mul_comm (X i),mul_comm (X j)]
       exact ((isHomogeneous_X K i).C_mul _).sub ((isHomogeneous_X K j).C_mul _),
    by simp [mul_comm],by simpa only [map_sub,map_mul,eval_X,eval_C,ne_eq,sub_eq_zero] using u⟩

theorem dual_avoid (o : Marked.Open x) (s : value Marked.system x = 0)
    (e : ¬OnMark x P) (i : Branch) : ¬ Parallel P (atPair x (branch x i)) := by
  rcases i with ⟨r,a⟩
  cases a
  · exact fun h => e ⟨r,h⟩
  intro h
  apply e
  refine ⟨r,?_⟩
  rw [paired o s]
  intro m n
  simp only [Pi.smul_apply,smul_eq_mul]
  rw [mul_left_comm,h,mul_left_comm]

theorem away (o : Marked.Open x) (s : value Marked.system x = 0)
    (e : ¬OnMark x P) :
    ∃ f : H 3 K, f.IsHomogeneous 20 ∧ eval P f ≠ 0 ∧
      ∀ i, eval (branch x i) (pull x f) = 0 := by
  classical
  choose l h v u using fun i => separate_linear (dual_avoid o s e i)
  refine ⟨∏ i, l i,?_,?_,fun i => ?_⟩
  · have a := IsHomogeneous.prod univ l (fun _ => 1) (fun i _ => h i)
    simpa [Branch,Node] using a
  · rw [map_prod]
    exact prod_ne_zero_iff.mpr fun i _ => u i
  rw [pull_at,map_prod]
  exact prod_eq_zero (mem_univ i) (v i)

end
end EPI.Incidence.Image
