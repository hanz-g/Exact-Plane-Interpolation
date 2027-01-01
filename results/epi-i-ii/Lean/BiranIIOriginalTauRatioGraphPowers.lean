import BiranIIOriginalTauPolynomialTruncation
import Mathlib.Tactic.Abel

/-! The marked graph in the two actual ratio coordinates over an arbitrary
commutative parameter ring. Its powers retain every regular base scalar. -/
namespace BiranII.OriginalTauRatioGraphPowers
open MvPolynomial OriginalTauPolynomialTruncation
set_option autoImplicit false
noncomputable section
universe u
variable (S : Type u) [CommRing S]
local notation "P" => MvPolynomial (Fin 2) S

private def shift (q : Fin 2 → S) : P →+* P :=
  eval₂Hom C (fun i => X i + C (q i))

private theorem shift_C (q : Fin 2 → S) (a : S) : shift S q (C a) = C a :=
  eval₂Hom_C _ _ _
private theorem shift_X (q : Fin 2 → S) (i : Fin 2) : shift S q (X i) = X i + C (q i) :=
  eval₂Hom_X' _ _ _
private theorem shift_neg_comp (q : Fin 2 → S) :
    (shift S (-q)).comp (shift S q) = RingHom.id P := by
  apply MvPolynomial.ringHom_ext
  · intro a
    change shift S (-q) (shift S q (C a)) = C a
    rw [shift_C, shift_C]
  · intro i
    change shift S (-q) (shift S q (X i)) = X i
    rw [shift_X, map_add, shift_X, shift_C, Pi.neg_apply, map_neg]
    abel

def ratioOriginToGraph (q : Fin 2 → S) : P ≃+* P where
  toFun := shift S (-q)
  invFun := shift S q
  left_inv := by
    intro x
    have h : (shift S q).comp (shift S (-q)) = RingHom.id P := by
      simpa only [neg_neg] using shift_neg_comp S (-q)
    exact RingHom.congr_fun h x
  right_inv := RingHom.congr_fun (shift_neg_comp S q)
  map_mul' := (shift S (-q)).map_mul
  map_add' := (shift S (-q)).map_add

theorem ratio_origin_to_graph_C (q : Fin 2 → S) (a : S) :
    ratioOriginToGraph S q (C a) = C a := shift_C S (-q) a

theorem ratio_origin_to_graph_X (q : Fin 2 → S) (i : Fin 2) :
    ratioOriginToGraph S q (X i) = X i - C (q i) := by
  change shift S (-q) (X i) = _
  rw [shift_X, Pi.neg_apply, map_neg, sub_eq_add_neg]

private theorem constantCoeff_kernel : RingHom.ker (constantCoeff : P →+* S) = idealOfVars (Fin 2) S := by
  ext p
  change constantCoeff p = 0 ↔ p ∈ idealOfVars (Fin 2) S
  rw [← pow_one (idealOfVars (Fin 2) S), mem_pow_idealOfVars_iff']
  constructor
  · intro h e he
    have h0 : e = 0 := by
      ext i
      have hle := Finsupp.le_degree i e
      have hi : e i = 0 := by omega
      exact hi
    subst e
    exact h
  · intro h
    exact h 0 (by simp)

theorem ratio_graph_eval_kernel (q : Fin 2 → S) :
    RingHom.ker (MvPolynomial.eval q) =
      Ideal.span (Set.range fun i : Fin 2 => (X i - C (q i) : P)) := by
  let e := ratioOriginToGraph S q
  have hc : (MvPolynomial.eval q).comp e.toRingHom = (constantCoeff : P →+* S) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change MvPolynomial.eval q (e (C a)) = constantCoeff (C a)
      rw [ratio_origin_to_graph_C, eval_C, constantCoeff_C]
    · intro i
      change MvPolynomial.eval q (e (X i)) = constantCoeff (X i)
      rw [ratio_origin_to_graph_X, map_sub, eval_X, eval_C, sub_self, constantCoeff_X]
  have he : (idealOfVars (Fin 2) S).map e.toRingHom = RingHom.ker (MvPolynomial.eval q) := by
    rw [← constantCoeff_kernel S, ← hc, ← RingHom.comap_ker]
    exact Ideal.map_comap_of_surjective e.toRingHom e.surjective _
  rw [← he, idealOfVars, Ideal.map_span, ← Set.range_comp']
  apply congrArg Ideal.span
  apply congrArg Set.range
  funext i
  exact ratio_origin_to_graph_X S q i

theorem ratio_graph_power_regular (q : Fin 2 → S) (m : ℕ) (a : S) (ha : IsLeftRegular a) :
    IsLeftRegular (Ideal.Quotient.mk ((RingHom.ker (MvPolynomial.eval q))^m) (C a)) := by
  let K := idealOfVars (Fin 2) S
  let G := RingHom.ker (MvPolynomial.eval q)
  let e := ratioOriginToGraph S q
  have hKG : K.map e.toRingHom = G := by
    change (idealOfVars (Fin 2) S).map (ratioOriginToGraph S q).toRingHom =
      RingHom.ker (MvPolynomial.eval q)
    rw [ratio_graph_eval_kernel S q, idealOfVars, Ideal.map_span, ← Set.range_comp']
    apply congrArg Ideal.span
    apply congrArg Set.range
    funext i
    exact ratio_origin_to_graph_X S q i
  have hm : (K^m).map e.toRingHom = G^m :=
    (Ideal.map_pow e.toRingHom K m).trans (congrArg (fun L : Ideal P => L^m) hKG)
  let E : (P ⧸ K^m) ≃+* (P ⧸ G^m) := Ideal.quotientEquiv _ _ e hm.symm
  let L := polynomialTruncationLinearEquiv S m
  have hbase : IsLeftRegular (Ideal.Quotient.mk (K^m) (C a)) := by
    intro x y h
    apply L.injective
    have hmul : (algebraMap S (P ⧸ K^m) a) * x = (algebraMap S (P ⧸ K^m) a) * y := h
    have h' : a • x = a • y :=
      (Algebra.smul_def a x).trans (hmul.trans (Algebra.smul_def a y).symm)
    have h'' : a • L x = a • L y := by simpa only [map_smul] using congrArg L h'
    ext i
    have hi := DFunLike.congr_fun h'' i
    change a * L x i = a * L y i at hi
    exact ha hi
  have hscalar : E (Ideal.Quotient.mk (K^m) (C a)) = Ideal.Quotient.mk (G^m) (C a) :=
    (Ideal.quotientEquiv_mk _ _ _ _ _).trans (congrArg (Ideal.Quotient.mk (G^m))
      (ratio_origin_to_graph_C S q a))
  intro x y h
  obtain ⟨x, rfl⟩ := E.surjective x
  obtain ⟨y, rfl⟩ := E.surjective y
  apply congrArg E
  apply hbase
  apply E.injective
  simpa only [map_mul, hscalar] using h

end
end BiranII.OriginalTauRatioGraphPowers
