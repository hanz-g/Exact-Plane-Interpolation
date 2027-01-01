import EPI.Maximum

/-! The balanced list minimizes the number of imposed conditions.
The equality case records every minimizing list including permutations. -/
namespace EPI.Ten
open EPI.Sextic EPI.Roster EPI.Roster.Direct EPI.TenSmall
open EPIShared.ActualAtSitesMatrix BiranII Module EPI.Orders
open EPI.MarkedCenter EPI.ChartExtension
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536

variable {K : Type*} [Field K] {p : Fin 10 → K × K}
variable {d m k : ℕ} {n : Fin 10 → ℕ}

def balanced (b : ℕ) (J : Finset (Fin 10)) (i : Fin 10) : ℕ :=
  if i ∈ J then b+1 else b

def leastCost (s : ℕ) := 10*tri (s/10) + s%10*(s/10+1)

theorem balanced_total (b : ℕ) (J : Finset (Fin 10)) :
    ∑ i, balanced b J i = 10*b + J.card := by
  have u : ∀ i, balanced b J i = b + if i ∈ J then 1 else 0 := by
    intro i
    simp [balanced,apply_ite (b+·)]
  simp_rw [u]
  simp [Finset.sum_add_distrib]

theorem balanced_length (b : ℕ) (J : Finset (Fin 10)) :
    jetLength (balanced b J) = 10*tri b + J.card*(b+1) := by
  have u : ∀ i, tri (balanced b J i) = tri b + if i ∈ J then b+1 else 0 := by
    intro i
    unfold balanced
    split <;> simp [tri_step,add_assoc]
  unfold jetLength
  simp_rw [u]
  simp [Finset.sum_add_distrib]

theorem least_attained (s : ℕ) : ∃ J : Finset (Fin 10),
    ∑ i, balanced (s/10) J i = s ∧ jetLength (balanced (s/10) J) = leastCost s := by
  obtain ⟨J,_,e⟩ := Finset.le_card_iff_exists_subset_card.mp
    (show s%10 ≤ (Finset.univ (α:=Fin 10)).card by simp;omega)
  refine ⟨J,?_,?_⟩
  · rw [balanced_total,e];omega
  rw [balanced_length,e,leastCost]

theorem tangent_tri (x b : ℕ) : x*(b+1) ≤ tri x + tri b := by
  have l := tri_double x
  have r := tri_double b
  rcases le_or_gt x b with k|k
  · nlinarith [Nat.sub_add_cancel k]
  · nlinarith [Nat.sub_add_cancel k.le]

theorem tangent_eq (x b : ℕ) : x*(b+1) = tri x + tri b ↔ x = b ∨ x = b+1 := by
  constructor
  · intro h
    have z : ((x : ℤ)-b)*(x-b-1) = 0 := by
      have a : 2*(tri x:ℤ)=x*((x:ℤ)+1) := by exact_mod_cast tri_double x
      have c : 2*(tri b:ℤ)=b*((b:ℤ)+1) := by exact_mod_cast tri_double b
      have g : (x:ℤ)*(b+1) = (tri x:ℤ)+tri b := by exact_mod_cast h
      nlinarith
    rcases mul_eq_zero.mp z with u|u <;> omega
  rintro (e|e) <;> rw [e] <;> nlinarith [tri_step b,tri_double b]


theorem cost_identity (s : ℕ) : leastCost s + 10*tri (s/10) = s*(s/10+1) := by
  let b := s/10
  have e : s = 10*b+s%10 := by unfold b;omega
  change 10*tri b+s%10*(b+1)+10*tri b = s*(b+1)
  nlinarith [congrArg (fun x => x*(b+1)) e,tri_double b]

theorem costs (n : Fin 10 → ℕ) :
    leastCost (∑ i, n i) ≤ jetLength n ∧
    (leastCost (∑ i, n i) = jetLength n ↔
      ∀ i, n i = (∑ j, n j)/10 ∨ n i = (∑ j, n j)/10+1) := by
  let b := (∑ i, n i)/10
  have f : ∀ i ∈ Finset.univ, n i*(b+1) ≤ tri (n i)+tri b :=
    fun i _ => tangent_tri _ _
  have l := Finset.sum_le_sum f
  have e := Finset.sum_eq_sum_iff_of_le f
  have t : leastCost (∑ i, n i)+10*tri b = (∑ i, n i)*(b+1) := cost_identity _
  rw [← Finset.sum_mul,← t,Finset.sum_add_distrib] at e l
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,
    add_le_add_iff_right,add_left_inj,Finset.mem_univ,forall_true_left,tangent_eq] at e l
  exact ⟨l,e⟩

theorem S_lower (hd : 0 < d) (a : VeryGeneral p) {s : ℕ}
    (pos : leastCost s < tri (d+1)) : s ≤ S p d := by
  obtain ⟨J,e,h⟩ := least_attained s
  refine e.symm.trans_le (a.le_S hd ?_)
  refine lt_of_lt_of_le ?_ (space_lower _ _ _)
  rw [h]
  omega

end
end EPI.Ten
