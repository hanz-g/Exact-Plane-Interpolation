import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Constructions
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Paper II, Lemma 4.4 final relative-open consequence. The two-coordinate path on the
nonnegative unit sphere supplies nearby points with an irrational coordinate. At sum three,
decrease the smaller positive coordinate and increase the larger one along that same circle;
their sum strictly decreases. -/
namespace BiranII
open Set
open scoped BigOperators
noncomputable section
set_option autoImplicit false

private theorem original_unit_pair_perturbation
    {n : ℕ} (U : Set (Fin n → ℝ)) (hU : IsOpen U)
    (w : Fin n → ℝ) (hw : w ∈ U) (hW : ∀ l, 0 ≤ w l)
    (hIso : (∑ l,(w l)^2) = 1)
    (i j : Fin n) (hij : i ≠ j) (hj : 0 < w j) :
    ∃ v ∈ U, (∀ l, 0 ≤ v l) ∧ (∑ l,(v l)^2) = 1 ∧ Irrational (v j) ∧
      (w j ≤ w i → (∑ l,v l) < ∑ l,w l) := by
  classical
  let c (z : ℝ) := Real.sqrt ((w i)^2+(w j)^2-z^2)
  let V (z : ℝ) (l : Fin n) : ℝ :=
    if l=j then z else if l=i then c z else w l
  have hC : Continuous c :=
    Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2))
  have hV : Continuous V := by
    apply continuous_pi
    intro l
    by_cases hlj : l=j
    · subst l
      change Continuous (fun z : ℝ => if j=j then z else if j=i then c z else w j)
      have hId : (fun z : ℝ => if j=j then z else if j=i then c z else w j) =
          (id : ℝ → ℝ) := by
        funext z
        exact ite_eq_left (show j=j from rfl)
      rw [hId]
      exact continuous_id
    · by_cases hli : l=i
      · subst l
        change Continuous (fun z : ℝ => if i=j then z else if i=i then c z else w i)
        simp only [ite_eq_right hij]
        change Continuous c
        exact hC
      · simpa [V,hlj,hli] using (continuous_const : Continuous (fun _ : ℝ => w l))
  have hAt : V (w j) = w := by
    funext l
    by_cases hlj : l=j
    · subst l
      simp [V]
    · by_cases hli : l=i
      · subst l
        simp [V,hij,c,Real.sqrt_sq_eq_abs,abs_of_nonneg (hW i)]
      · simp [V,hlj,hli]
  have hOpen : IsOpen (V ⁻¹' U) := hU.preimage hV
  have hMember : w j ∈ V ⁻¹' U := by
    change V (w j) ∈ U
    rw [hAt]
    exact hw
  obtain ⟨ε,hε,hBall⟩ := Metric.isOpen_iff.mp hOpen (w j) hMember
  have hMax : max 0 (w j-ε) < w j := max_lt_iff.mpr ⟨hj,by linarith⟩
  obtain ⟨z,hIrr,hzLo,hzHi⟩ := exists_irrational_btwn hMax
  have hz : 0 < z := (le_max_left _ _).trans_lt hzLo
  have hzDist : dist z (w j) < ε := by
    rw [Real.dist_eq,abs_of_neg (sub_neg.mpr hzHi)]
    linarith [(le_max_right 0 (w j-ε)).trans_lt hzLo]
  have hVU : V z ∈ U := hBall (Metric.mem_ball.mpr hzDist)
  have hRad : 0 ≤ (w i)^2+(w j)^2-z^2 := by
    nlinarith [sq_nonneg (w i),mul_pos (sub_pos.mpr hzHi) (add_pos hj hz)]
  have hc2 : (c z)^2 = (w i)^2+(w j)^2-z^2 := Real.sq_sqrt hRad
  have hcp : 0 ≤ c z := Real.sqrt_nonneg _
  have hVi : V z i = c z := by simp [V,hij]
  have hVj : V z j = z := by simp [V]
  have hNonneg (l : Fin n) : 0 ≤ V z l := by
    by_cases hlj : l=j
    · subst l
      rw [hVj]
      exact hz.le
    · by_cases hli : l=i
      · subst l
        rw [hVi]
        exact hcp
      · simpa [V,hlj,hli] using hW l
  let S : Finset (Fin n) := (Finset.univ.erase i).erase j
  have hSplit (f : Fin n → ℝ) :
      (∑ l,f l) = (∑ l ∈ S,f l)+f j+f i := by
    have hiMem : i ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ i
    have hjMem : j ∈ (Finset.univ : Finset (Fin n)).erase i := by
      simp [Ne.symm hij]
    have h1 := Finset.sum_erase_add Finset.univ f hiMem
    have h2 := Finset.sum_erase_add (Finset.univ.erase i) f hjMem
    change (∑ l ∈ S,f l)+f j = ∑ l ∈ Finset.univ.erase i,f l at h2
    rw [← h2] at h1
    exact h1.symm
  have hOther (l : Fin n) (hl : l ∈ S) : V z l = w l := by
    have hl' : l ∈ (Finset.univ.erase i).erase j := hl
    have hj' := (Finset.mem_erase.mp hl').1
    have hi' := (Finset.mem_erase.mp (Finset.mem_erase.mp hl').2).1
    simp [V,hj',hi']
  have hOthersSq : (∑ l ∈ S,(V z l)^2) = ∑ l ∈ S,(w l)^2 :=
    Finset.sum_congr rfl (fun l hl => by rw [hOther l hl])
  have hOthers : (∑ l ∈ S,V z l) = ∑ l ∈ S,w l :=
    Finset.sum_congr rfl hOther
  have hNorm : (∑ l,(V z l)^2) = 1 := by
    rw [hSplit (fun l => (V z l)^2),hOthersSq,hVi,hVj,hc2]
    rw [hSplit (fun l => (w l)^2)] at hIso
    linarith
  refine ⟨V z,hVU,hNonneg,hNorm,by rwa [hVj],?_⟩
  intro hOrd
  have hRightPos : 0 ≤ w i+w j-z := by linarith [hW i]
  have hMul : 0 < (w j-z)*(w i-z) :=
    mul_pos (sub_pos.mpr hzHi) (sub_pos.mpr (hzHi.trans_le hOrd))
  have hLess : c z < w i+w j-z := by
    by_contra hn
    have hSq : (w i+w j-z)^2 ≤ (c z)^2 :=
      (sq_le_sq₀ hRightPos hcp).2 (le_of_not_gt hn)
    nlinarith [hMul,hSq,hc2]
  rw [hSplit (V z),hSplit w,hOthers,hVi,hVj]
  linarith


theorem original_rational_small_patch_sum_gt_three
    {n : ℕ} (hn : 2 ≤ n) (U : Set (Fin n → ℝ)) (hU : IsOpen U)
    (hRat : ∀ v ∈ U, (∀ l, 0 ≤ v l) → (∑ l,(v l)^2) = 1 →
      (∑ l,v l) < 3 → ∀ l, ¬ Irrational (v l))
    (w : Fin n → ℝ) (hw : w ∈ U) (hW : ∀ l, 0 ≤ w l)
    (hIso : (∑ l,(w l)^2) = 1) :
    3 < ∑ l,w l := by
  classical
  obtain ⟨j,hj⟩ : ∃ j, 0 < w j := by
    by_contra h
    have hz (l : Fin n) : w l = 0 :=
      le_antisymm (le_of_not_gt (fun hl => h ⟨l,hl⟩)) (hW l)
    simp [hz] at hIso
  let _ : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  rcases lt_trichotomy (∑ l,w l) 3 with hLt | hEq | hGt
  · exfalso
    obtain ⟨i,hij⟩ := exists_ne j
    let V : Set (Fin n → ℝ) := U ∩ {v | (∑ l,v l) < 3}
    have hSum : Continuous (fun v : Fin n → ℝ => ∑ l,v l) :=
      continuous_finsetSum _ (fun l _ => continuous_apply l)
    have hVO : IsOpen V := hU.inter (isOpen_lt hSum continuous_const)
    have hwV : w ∈ V := ⟨hw,hLt⟩
    obtain ⟨v,hv,hvW,hvIso,hvIrr,_⟩ :=
      original_unit_pair_perturbation V hVO w hwV hW hIso i j hij hj
    have hv' : v ∈ U ∧ (∑ l,v l) < 3 := hv
    exact (hRat v hv'.1 hvW hvIso hv'.2 j) hvIrr
  · exfalso
    obtain ⟨i,hij,hi⟩ : ∃ i, i ≠ j ∧ 0 < w i := by
      by_contra h
      have hz (l : Fin n) (hl : l ≠ j) : w l = 0 :=
        le_antisymm (le_of_not_gt (fun ht => h ⟨l,hl,ht⟩)) (hW l)
      have hSum : (∑ l,w l) = w j := by
        rw [Finset.sum_eq_single j]
        · intro l _ hl
          exact hz l hl
        · intro h
          exact (h (Finset.mem_univ j)).elim
      have hSumSq : (∑ l,(w l)^2) = (w j)^2 := by
        rw [Finset.sum_eq_single j]
        · intro l _ hl
          simp [hz l hl]
        · intro h
          exact (h (Finset.mem_univ j)).elim
      rw [hSum] at hEq
      rw [hSumSq] at hIso
      nlinarith
    rcases le_total (w j) (w i) with hji | hij'
    · obtain ⟨v,hv,hvW,hvIso,hvIrr,hLess⟩ :=
        original_unit_pair_perturbation U hU w hw hW hIso i j hij hj
      exact (hRat v hv hvW hvIso ((hLess hji).trans_eq hEq) j) hvIrr
    · obtain ⟨v,hv,hvW,hvIso,hvIrr,hLess⟩ :=
        original_unit_pair_perturbation U hU w hw hW hIso j i hij.symm hi
      exact (hRat v hv hvW hvIso ((hLess hij').trans_eq hEq) i) hvIrr
  · exact hGt

end
end BiranII
