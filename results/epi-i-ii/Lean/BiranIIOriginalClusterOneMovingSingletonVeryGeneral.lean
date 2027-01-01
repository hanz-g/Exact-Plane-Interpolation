import BiranIIOriginalMovingSingletonPlaneRank
import EPI.CriteriaIntersection
import Mathlib.Data.Set.Countable

/-! One actual ordinary singleton, moving on the genuine affine line
through its original point, with every other original proper mark and
all original near-direction data fixed. A single countable bad set works
for all original integral order lists and degrees at once. The new
literal proper roster is injective, and every effective system on it
was effective on the same original roster. -/
namespace BiranII.OriginalClusterOneMovingSingletonVeryGeneral
open EPI.Quartet EPI.Quartet.Cluster
open BiranII.OriginalMovingSingletonPlaneRank
open scoped BigOperators
set_option autoImplicit false
noncomputable section
universe u w z
variable {k : Type u} [Field k] [CharZero k] [Uncountable k]
variable {I : Type w} [Fintype I] {J : Type z} [Fintype J]

theorem actual_original_cluster_one_moving_singleton_very_general
    (p : I ⊕ J → k × k) (hp : Function.Injective p)
    (o : J → Cluster k) (chosen : I) :
    ∃ bad : Set k, bad.Countable ∧ (∃ t : k, t ∉ bad) ∧
      ∀ t : k, t ∉ bad →
        let p' := actualOriginalMovingSingletonProper p chosen t
        t ≠ (p (.inl chosen)).2 ∧ Function.Injective p' ∧
        p' (.inl chosen) = ((p (.inl chosen)).1,t) ∧
        (∀ b, b ≠ .inl chosen → p' b = p b) ∧
        (∀ (n : I → ℕ) (w : J → Orders) (d h : ℕ),
          let F (P : I ⊕ J → k × k) (r : ℕ) :=
            EPI.Endpoint.dimensions P (actualOriginalMovingSingletonOrder n chosen r) o w (d+1)
          2*F p' (h+1) ≤ F p' h + F p' (h+2) + 1 ∧ F p' h ≤ F p h) ∧
        ∀ (n : I → ℕ) (w : J → Orders) (d : ℕ),
          Criteria.EffectiveAt n o w p' d → Criteria.EffectiveAt n o w p d := by
  classical
  let C := (I → ℕ) × (J → ℕ) × (J × Fin 3 → ℕ) × ℕ × ℕ
  let _ : Countable C :=
    inferInstanceAs (Countable ((I → ℕ) × (J → ℕ) × (J × Fin 3 → ℕ) × ℕ × ℕ))
  let W (a : C) (j : J) : Orders :=
    ⟨a.2.1 j,a.2.2.1 (j,0),a.2.2.1 (j,1),a.2.2.1 (j,2)⟩
  have hOp (a : C) :
      ∃ z : Polynomial k, z ≠ 0 ∧ ∀ t, z.eval t ≠ 0 →
        let p' := actualOriginalMovingSingletonProper p chosen t
        let F (P : I ⊕ J → k × k) (r : ℕ) :=
          EPI.Endpoint.dimensions P (actualOriginalMovingSingletonOrder a.1 chosen r) o
            (W a) (a.2.2.2.1+1)
        2*F p' (a.2.2.2.2+1) ≤ F p' a.2.2.2.2 + F p' (a.2.2.2.2+2) + 1 ∧
        F p' a.2.2.2.2 ≤ F p a.2.2.2.2 :=
    actual_original_moving_singleton_plane_rank p o chosen a.1 (W a) a.2.2.2.1 a.2.2.2.2
  choose P hP hR using hOp
  let bad : Set k := (⋃ a : C, {t | Polynomial.IsRoot (P a) t}) ∪
    Set.range (fun b : I ⊕ J => (p b).2)
  have hBad : bad.Countable :=
    (Set.countable_iUnion (fun a => (Polynomial.finite_setOfPred_isRoot (hP a)).countable)).union
      (Set.finite_range (fun b : I ⊕ J => (p b).2)).countable
  have hEx : ∃ t : k, t ∉ bad := by
    by_contra! h
    exact Set.not_countable_univ (α := k) (hBad.mono fun t _ => h t)
  refine ⟨bad,hBad,hEx,?_⟩
  intro t ht p'
  have hAvoid (b : I ⊕ J) : t ≠ (p b).2 :=
    fun he => ht (Or.inr ⟨b,he.symm⟩)
  have hEval (a : C) : (P a).eval t ≠ 0 :=
    fun he => ht (Or.inl (Set.mem_iUnion.mpr ⟨a,he⟩))
  have hMove : p' (.inl chosen) = ((p (.inl chosen)).1,t) := by
    change (if chosen=chosen then ((p (.inl chosen)).1,t) else p (.inl chosen)) = _
    exact ite_eq_left rfl
  have hFixed (b : I ⊕ J) (hb : b ≠ .inl chosen) : p' b = p b := by
    rcases b with i|j
    · have hi : i ≠ chosen := fun he => hb (congrArg Sum.inl he)
      change (if i=chosen then ((p (.inl chosen)).1,t) else p (.inl i)) = _
      exact ite_eq_right hi
    · rfl
  have hp' : Function.Injective p' := by
    intro b c he
    by_cases hb : b = .inl chosen
    · subst b
      by_cases hc : c = .inl chosen
      · exact hc.symm
      · exact (hAvoid c (congrArg Prod.snd (hMove.symm.trans (he.trans (hFixed c hc))))).elim
    · by_cases hc : c = .inl chosen
      · subst c
        exact (hAvoid b (congrArg Prod.snd (hMove.symm.trans (he.symm.trans (hFixed b hb))))).elim
      · exact hp ((hFixed b hb).symm.trans (he.trans (hFixed c hc)))
  have hAll (n : I → ℕ) (w : J → Orders) (d h : ℕ) :
      let F (P : I ⊕ J → k × k) (r : ℕ) :=
        EPI.Endpoint.dimensions P (actualOriginalMovingSingletonOrder n chosen r) o w (d+1)
      2*F p' (h+1) ≤ F p' h + F p' (h+2) + 1 ∧ F p' h ≤ F p h := by
    let c : C := (n,fun j => (w j).l,fun r =>
      (![ (w r.1).p,(w r.1).q,(w r.1).r] : Fin 3 → ℕ) r.2,d,h)
    have hW : W c = w := by
      funext j
      change (⟨(w j).l,(w j).p,(w j).q,(w j).r⟩ : Orders) = w j
      cases w j
      rfl
    have hh := hR c t (hEval c)
    change 2*EPI.Endpoint.dimensions p' (actualOriginalMovingSingletonOrder n chosen (h+1)) o (W c) (d+1) ≤
        EPI.Endpoint.dimensions p' (actualOriginalMovingSingletonOrder n chosen h) o (W c) (d+1) +
        EPI.Endpoint.dimensions p' (actualOriginalMovingSingletonOrder n chosen (h+2)) o (W c) (d+1) + 1 ∧
        EPI.Endpoint.dimensions p' (actualOriginalMovingSingletonOrder n chosen h) o (W c) (d+1) ≤
          EPI.Endpoint.dimensions p (actualOriginalMovingSingletonOrder n chosen h) o (W c) (d+1) at hh
    rw [hW] at hh
    exact hh
  refine ⟨hAvoid (.inl chosen),hp',hMove,hFixed,hAll,?_⟩
  intro n w d hEff
  have hN : actualOriginalMovingSingletonOrder n chosen (n chosen) = n := by
    funext i
    by_cases hi : i=chosen
    · subst i
      exact ite_eq_left rfl
    · exact ite_eq_right hi
  have hh := (hAll n w d (n chosen)).2
  change EPI.Endpoint.dimensions p' (actualOriginalMovingSingletonOrder n chosen (n chosen)) o w (d+1) ≤
    EPI.Endpoint.dimensions p (actualOriginalMovingSingletonOrder n chosen (n chosen)) o w (d+1) at hh
  rw [hN] at hh
  exact (Criteria.positive_iff n o w p d).mp
    (lt_of_lt_of_le ((Criteria.positive_iff n o w p' d).mpr hEff) hh)

end
end BiranII.OriginalClusterOneMovingSingletonVeryGeneral
