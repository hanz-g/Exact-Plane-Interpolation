import BiranIINativeThreeReesLaurentSections
import BiranIINativeThreeReesLaurentCone
import Mathlib.Tactic.FinCases

/-! Actual pair/triple cochains on the literal codimension-three Rees
Proj with the actual structure twist O(0). The exact Laurent cone
coefficient primitives are lifted to genuine native sections. -/
namespace BiranII.NativeThreeReesThreeOpenPrimitive
open AlgebraicGeometry CategoryTheory Opposite
open BiranII.NativeThreeReesLaurentFraction BiranII.NativeThreeReesLaurentSections
open BiranII.NativeThreeReesLaurentCone
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable (k : Type u) [Field k]

abbrev mS (i : Fin 3) : Fin 3 →₀ ℕ := Finsupp.single i 1
abbrev mP (i j : Fin 3) : Fin 3 →₀ ℕ := mS i + mS j
abbrev mT : Fin 3 →₀ ℕ := mP 0 1 + mS 2

theorem degreeS (i : Fin 3) : (mS i).degree = 1 := Finsupp.degree_single i 1
theorem degreeP (i j : Fin 3) : (mP i j).degree = 2 := by
  simp only [mP,map_add,degreeS]
theorem degreeT : mT.degree = 3 := by simp only [mT,map_add,degreeS]
theorem posS (i : Fin 3) : 0 < (mS i).degree := (degreeS i).symm ▸ Nat.one_pos
theorem posP (i j : Fin 3) : 0 < (mP i j).degree := (degreeP i j).symm ▸ Nat.succ_pos 1
theorem posT : 0 < mT.degree := degreeT.symm ▸ Nat.succ_pos 2

abbrev S (i : Fin 3) := U k (mS i)
abbrev P (i j : Fin 3) := U k (mP i j)
abbrev T := U k mT

theorem pair_eq (i j : Fin 3) : P k i j = S k i ⊓ S k j :=
  open_add k (mS i) (mS j)
theorem triple_eq : T k = (S k 0 ⊓ S k 1) ⊓ S k 2 :=
  (open_add k (mP 0 1) (mS 2)).trans
    (congrArg (fun W : (Xr k).Opens => W ⊓ S k 2) (pair_eq k 0 1))
theorem pair_left (i j : Fin 3) : P k i j ≤ S k i := (pair_eq k i j).le.trans inf_le_left
theorem pair_right (i j : Fin 3) : P k i j ≤ S k j := (pair_eq k i j).le.trans inf_le_right
theorem triple_single (i : Fin 3) : T k ≤ S k i := by
  rw [triple_eq]
  fin_cases i
  · exact inf_le_left.trans inf_le_left
  · exact inf_le_left.trans inf_le_right
  · exact inf_le_right
theorem triple_pair (i j : Fin 3) : T k ≤ P k i j :=
  (le_inf (triple_single k i) (triple_single k j)).trans (pair_eq k i j).ge

def codeHom (m : Fin 3 →₀ ℕ) (hm : 0 < m.degree) : Γ(O k,U k m) →+ Exponent →₀ k where
  toFun := sectionCode k m hm
  map_zero' := by
    let z : Γ(O k,U k m) := 0
    have h := actual_section_code_sub k m hm z z
    simpa only [sub_self] using h
  map_add' a b := by
    let z : Γ(O k,U k m) := 0
    have hz : sectionCode k m hm z = 0 := by
      simpa only [sub_self] using actual_section_code_sub k m hm z z
    calc
      sectionCode k m hm (a+b) = sectionCode k m hm (a-(z-b)) := by
        rw [zero_sub,sub_neg_eq_add]
      _ = _ := by
        rw [actual_section_code_sub,actual_section_code_sub,hz,zero_sub,sub_neg_eq_add]

theorem codeHom_injective (m : Fin 3 →₀ ℕ) (hm : 0 < m.degree) :
    Function.Injective (codeHom k m hm) := actual_section_code_injective k m hm

theorem codeHom_res {m n : Fin 3 →₀ ℕ} (hm : 0 < m.degree) (hn : 0 < n.degree)
    (h : U k n ≤ U k m) (s : Γ(O k,U k m)) :
    codeHom k n hn (res k h s) = codeHom k m hm s :=
  actual_section_code_restriction k m n hm hn h s

private theorem codeCone (m : Fin 3 →₀ ℕ) (hm : 0 < m.degree) (s : Γ(O k,U k m)) :
    InCone (codeHom k m hm s) := (actual_section_code_support k m hm s).1

private theorem code_neg_zero (m : Fin 3 →₀ ℕ) (hm : 0 < m.degree)
    (s : Γ(O k,U k m)) (e : Exponent) (i : Fin 3) (hi : m i = 0)
    (he : e i < 0) : codeHom k m hm s e = 0 := by
  by_contra hn
  have hp := (actual_section_code_support k m hm s).2 e
    (Finsupp.mem_support_iff.mpr hn) i hi
  exact (not_lt_of_ge hp) he

private theorem lift_single (i : Fin 3) (F : Exponent →₀ k) (hD : InCone F)
    (hF : ∀ (e : Exponent) (j : Fin 3), j ≠ i → e j < 0 → F e = 0) :
    ∃ a : Γ(O k,S k i), codeHom k (mS i) (posS i) a = F := by
  apply actual_laurent_code_lifts_to_section k _ (posS i) F hD
  intro e he j hj
  have hji : j ≠ i := by
    intro h
    subst j
    change Finsupp.single i 1 i = 0 at hj
    simp at hj
  exact le_of_not_gt fun h => Finsupp.mem_support_iff.mp he (hF e j hji h)

theorem actual_rees_pair_cocycle_is_native_coboundary
    (a₀₁ : Γ(O k,P k 0 1)) (a₀₂ : Γ(O k,P k 0 2)) (a₁₂ : Γ(O k,P k 1 2))
    (h : res k (triple_pair k 1 2) a₁₂ - res k (triple_pair k 0 2) a₀₂ +
      res k (triple_pair k 0 1) a₀₁ = 0) :
    ∃ (b₀ : Γ(O k,S k 0)) (b₁ : Γ(O k,S k 1)) (b₂ : Γ(O k,S k 2)),
      res k (pair_right k 0 1) b₁ - res k (pair_left k 0 1) b₀ = a₀₁ ∧
      res k (pair_right k 0 2) b₂ - res k (pair_left k 0 2) b₀ = a₀₂ ∧
      res k (pair_right k 1 2) b₂ - res k (pair_left k 1 2) b₁ = a₁₂ := by
  let F₀₁ := codeHom k (mP 0 1) (posP 0 1) a₀₁
  let F₀₂ := codeHom k (mP 0 2) (posP 0 2) a₀₂
  let F₁₂ := codeHom k (mP 1 2) (posP 1 2) a₁₂
  have hc : F₁₂-F₀₂+F₀₁ = 0 := by
    have h' := congrArg (codeHom k mT posT) h
    rw [map_add,map_sub,map_zero,codeHom_res,codeHom_res,codeHom_res] at h'
    exact h'
  have h₂ (e : Exponent) (he : e 2 < 0) : F₀₁ e = 0 :=
    code_neg_zero k _ (posP 0 1) a₀₁ e 2 (by simp [mP,mS,Finsupp.add_apply]) he
  have h₁ (e : Exponent) (he : e 1 < 0) : F₀₂ e = 0 :=
    code_neg_zero k _ (posP 0 2) a₀₂ e 1 (by simp [mP,mS,Finsupp.add_apply]) he
  have h₀ (e : Exponent) (he : e 0 < 0) : F₁₂ e = 0 :=
    code_neg_zero k _ (posP 1 2) a₁₂ e 0 (by simp [mP,mS,Finsupp.add_apply]) he
  obtain ⟨B₀,B₁,B₂,hD₀,hD₁,hD₂,hB₀,hB₁,hB₂,h01,h02,h12⟩ :=
    native_three_Rees_cone_cocycle_finite_primitive F₀₁ F₀₂ F₁₂
      (codeCone k _ (posP 0 1) a₀₁) (codeCone k _ (posP 0 2) a₀₂)
      (codeCone k _ (posP 1 2) a₁₂) h₂ h₁ h₀ hc
  obtain ⟨b₀,hb₀⟩ := lift_single k 0 B₀ hD₀ (by
    intro e j hj he
    fin_cases j
    · exact (hj rfl).elim
    · exact hB₀ e (Or.inl he)
    · exact hB₀ e (Or.inr he))
  obtain ⟨b₁,hb₁⟩ := lift_single k 1 B₁ hD₁ (by
    intro e j hj he
    fin_cases j
    · exact hB₁ e (Or.inl he)
    · exact (hj rfl).elim
    · exact hB₁ e (Or.inr he))
  obtain ⟨b₂,hb₂⟩ := lift_single k 2 B₂ hD₂ (by
    intro e j hj he
    fin_cases j
    · exact hB₂ e (Or.inl he)
    · exact hB₂ e (Or.inr he)
    · exact (hj rfl).elim)
  refine ⟨b₀,b₁,b₂,?_,?_,?_⟩
  · apply codeHom_injective k (mP 0 1) (posP 0 1)
    rw [map_sub,codeHom_res k (posS 1) (posP 0 1) (pair_right k 0 1) b₁,
      codeHom_res k (posS 0) (posP 0 1) (pair_left k 0 1) b₀,hb₁,hb₀]
    exact h01
  · apply codeHom_injective k (mP 0 2) (posP 0 2)
    rw [map_sub,codeHom_res k (posS 2) (posP 0 2) (pair_right k 0 2) b₂,
      codeHom_res k (posS 0) (posP 0 2) (pair_left k 0 2) b₀,hb₂,hb₀]
    exact h02
  · apply codeHom_injective k (mP 1 2) (posP 1 2)
    rw [map_sub,codeHom_res k (posS 2) (posP 1 2) (pair_right k 1 2) b₂,
      codeHom_res k (posS 1) (posP 1 2) (pair_left k 1 2) b₁,hb₂,hb₁]
    exact h12

theorem actual_rees_triple_sum (s : Γ(O k,T k)) :
    ∃ (s₀₁ : Γ(O k,P k 0 1)) (s₀₂ : Γ(O k,P k 0 2)) (s₁₂ : Γ(O k,P k 1 2)),
      res k (triple_pair k 0 1) s₀₁ + res k (triple_pair k 0 2) s₀₂ +
        res k (triple_pair k 1 2) s₁₂ = s := by
  let F := codeHom k mT posT s
  obtain ⟨F₀₁,F₀₂,F₁₂,hD₀₁,hD₀₂,hD₁₂,h₂,h₁,h₀,hSum⟩ :=
    native_three_Rees_cone_triple_sum F (codeCone k mT posT s)
  obtain ⟨s₀₁,hs₀₁⟩ := actual_laurent_code_lifts_to_section k (mP 0 1)
    (posP 0 1) F₀₁ hD₀₁ (by
      intro e he i hi
      fin_cases i
      · simp [mP,mS,Finsupp.add_apply] at hi
      · simp [mP,mS,Finsupp.add_apply] at hi
      · exact h₂ e he)
  obtain ⟨s₀₂,hs₀₂⟩ := actual_laurent_code_lifts_to_section k (mP 0 2)
    (posP 0 2) F₀₂ hD₀₂ (by
      intro e he i hi
      fin_cases i
      · simp [mP,mS,Finsupp.add_apply] at hi
      · exact h₁ e he
      · simp [mP,mS,Finsupp.add_apply] at hi)
  obtain ⟨s₁₂,hs₁₂⟩ := actual_laurent_code_lifts_to_section k (mP 1 2)
    (posP 1 2) F₁₂ hD₁₂ (by
      intro e he i hi
      fin_cases i
      · exact h₀ e he
      · simp [mP,mS,Finsupp.add_apply] at hi
      · simp [mP,mS,Finsupp.add_apply] at hi)
  change codeHom k (mP 0 1) (posP 0 1) s₀₁ = F₀₁ at hs₀₁
  change codeHom k (mP 0 2) (posP 0 2) s₀₂ = F₀₂ at hs₀₂
  change codeHom k (mP 1 2) (posP 1 2) s₁₂ = F₁₂ at hs₁₂
  refine ⟨s₀₁,s₀₂,s₁₂,?_⟩
  apply codeHom_injective k mT posT
  rw [map_add,map_add,codeHom_res k (posP 0 1) posT (triple_pair k 0 1) s₀₁,
    codeHom_res k (posP 0 2) posT (triple_pair k 0 2) s₀₂,
    codeHom_res k (posP 1 2) posT (triple_pair k 1 2) s₁₂,hs₀₁,hs₀₂,hs₁₂]
  exact hSum

end
end BiranII.NativeThreeReesThreeOpenPrimitive
