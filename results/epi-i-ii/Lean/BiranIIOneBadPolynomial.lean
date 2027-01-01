import BiranIIOneInvolution

/-! A polynomial certificate for binary transversality on the fixed
one-dimensional family. Only the dimension of the moving space enters
the degree bound. -/
namespace BiranII.BinaryTest
open EPIShared.BinaryFlag Matrix Polynomial Module
set_option autoImplicit false
noncomputable section
variable {K : Type*} [Field K] {u v n : ℕ}

theorem enlarge (U : Submodule K (Fin n → K)) (hm : finrank K U ≤ u) (hn : u ≤ n) :
    ∃ W : Submodule K (Fin n → K), U ≤ W ∧ finrank K W = u := by
  induction u,hm using Nat.le_induction with
  | base => exact ⟨U, le_rfl, rfl⟩
  | succ i hi ih =>
    obtain ⟨W,uw,w⟩ := ih (by omega)
    have nt : W ≠ ⊤ := by
      rw [Ne, Submodule.eq_top_iff_finrank_eq, w]
      simp only [Module.finrank_pi, Fintype.card_fin]
      omega
    obtain ⟨x,hx⟩ : ∃ x, x ∉ W := by
      by_contra! all
      exact nt (top_unique (fun x _ => all x))
    exact ⟨_, uw.trans le_sup_left, (Submodule.finrank_sup_span_singleton hx).trans (congrArg Nat.succ w)⟩

theorem total_degrees {m : ℕ} (p : Fin u → K[X]) (mono : StrictMono (fun i => (p i).natDegree))
    (l : ∀ i, (p i).natDegree < u+m) :
    ∑ i, (p i).natDegree ≤ (∑ i : Fin u, i.val) + u*m := by
  calc
    _ ≤ ∑ i : Fin u, (i.val + m) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have h := index_bound _ mono l i
      omega
    _ = _ := by simp [Finset.sum_add_distrib]

theorem full_rank_test [CharZero K] (U V : Submodule K (Fin n → K))
    (h : n ≤ finrank K U + finrank K V) :
    ∃ P : K[X], P ≠ 0 ∧ P.natDegree ≤ 2 * (finrank K V * (n - finrank K V)) ∧
      ∀ t, ¬ P.IsRoot t →
        n ≤ finrank K (U ⊔ V.map (twist n t).toLinearMap : Submodule K (Fin n → K)) := by
  let v := finrank K V
  let u := n-v
  have vv : v ≤ n := binary_dimension V
  have uv : u+v=n := Nat.sub_add_cancel vv
  have vu : v+u=n := by omega
  have uu : u ≤ finrank K U := Nat.sub_le_iff_le_add.mpr h
  obtain ⟨a,ha,na,ma,la⟩ := pivot_degrees U uu
  obtain ⟨b,hb,nb,mb,lb⟩ := pivot_degrees V (le_rfl : v ≤ finrank K V)
  let p := polynomialChart K n ∘ a
  let q := polynomialChart K n ∘ b
  have pp : Function.Injective fun i => ((p i).natDegree : K) :=
    Nat.cast_injective.comp ma.injective
  have qq : Function.Injective fun i => ((q i).natDegree : K) :=
    Nat.cast_injective.comp mb.injective
  obtain ⟨np,ep,_⟩ := paired_degree p q na nb pp qq
  refine ⟨_,np,?_,fun t ne => sum_rank t a b ha hb uv ne⟩
  have sp := total_degrees (m := v) p ma (fun i => (la i).trans_eq uv.symm)
  have sq := total_degrees (m := u) q mb (fun i => (lb i).trans_eq vu.symm)
  change (paired p q).det.natDegree ≤ 2 * (v * u)
  rw [mul_comm u v] at sp
  omega

theorem right_test [CharZero K] (U V : Submodule K (Fin n → K)) :
    ∃ P : K[X], P ≠ 0 ∧ P.natDegree ≤ 2 * (finrank K V * (n - finrank K V)) ∧
      ∀ t, ¬ P.IsRoot t → transverse U (V.map (twist n t).toLinearMap) := by
  by_cases h : n ≤ finrank K U + finrank K V
  · obtain ⟨P,a,b,f⟩ := full_rank_test U V h
    exact ⟨P,a,b, fun t e => (transverse_sum _ _).mpr ((min_le_left _ _).trans (f t e))⟩
  obtain ⟨W,uw,w⟩ := enlarge (u := n - finrank K V) U (by omega) (Nat.sub_le _ _)
  obtain ⟨P,a,b,f⟩ := full_rank_test W V (by omega)
  refine ⟨P,a,b,fun t e => ?_⟩
  let T := V.map (twist n t).toLinearMap
  have g : finrank K T = finrank K V := LinearEquiv.finrank_map_eq (twist n t) V
  have w0 := Submodule.finrank_sup_add_finrank_inf_eq W T
  have g0 : n ≤ finrank K (W ⊔ T : Submodule K (Fin n → K)) := f t e
  have ul : finrank K (U ⊓ T : Submodule K (Fin n → K)) ≤ finrank K (W ⊓ T : Submodule K (Fin n → K)) :=
    Submodule.finrank_mono (inf_le_inf_right _ uw)
  change transverse U T
  unfold transverse
  simp only [Module.finrank_pi, Fintype.card_fin]
  omega

end
end BiranII.BinaryTest
