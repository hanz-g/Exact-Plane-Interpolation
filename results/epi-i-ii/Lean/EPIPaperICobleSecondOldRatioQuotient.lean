import EPIPaperICobleSecondBlowupNativeQuotientTransition
import Mathlib.Algebra.Polynomial.Inductions

/-! The zero of the actual right ratio τ/g on the native g-chart has
the coefficient-zero base ring A/(τ). This is a literal ring and
coefficient-arrow comparison; density of the punctured old component
is a separate argument. -/
noncomputable section
namespace EPIPaperI.CobleSecondBlowupChart
open BiranII
open scoped Polynomial
universe u
variable {A : Type u} [CommRing A] (I : Ideal A) (t s : actualReesIndex I)

theorem nativeSecondOldRatioQuotient_overCut
    (E : (A[X] ⧸ seamRelationIdeal t.val s.val) ≃+* actualReesChart I t)
    (hC : ∀ a : A, E (Ideal.Quotient.mk _ (Polynomial.C a)) =
      algebraMap A (actualReesChart I t) a)
    (hX : E (Ideal.Quotient.mk _ Polynomial.X) = reesChartRatio I t s) :
    let B := actualReesChart I t
    let J := Ideal.span (Set.singleton (reesChartRatio I t s))
    let M := Ideal.span (Set.singleton s.val)
    ∃ F : B ⧸ J ≃+* A ⧸ M,
      ∀ a : A, F (Ideal.Quotient.mk J (algebraMap A B a)) = Ideal.Quotient.mk M a := by
  let B := actualReesChart I t
  let P := A[X]
  let y : B := reesChartRatio I t s
  let u : B := algebraMap A B t.val
  let τ : B := algebraMap A B s.val
  let K := seamRelationIdeal t.val s.val
  let J : Ideal B := Ideal.span (Set.singleton y)
  let M : Ideal A := Ideal.span (Set.singleton s.val)
  let q : A →+* A ⧸ M := Ideal.Quotient.mk M
  let Q : P →+* B := E.toRingHom.comp (Ideal.Quotient.mk K)
  let P₀ : P →+* A ⧸ M := q.comp Polynomial.constantCoeff
  have hτ : u * y = τ := cobleSecondNativeChart_ratio_relation I t s
  have hq : q s.val = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self s.val)
  have hRel : K ≤ P₀.ker := by
    change Ideal.span (Set.singleton (Polynomial.C t.val * Polynomial.X - Polynomial.C s.val)) ≤ _
    apply Ideal.span_le.mpr
    intro p hp
    have heq : p = Polynomial.C t.val * Polynomial.X - Polynomial.C s.val :=
      Set.mem_singleton_iff.mp hp
    subst p
    have hCₛ : P₀ (Polynomial.C s.val) = 0 :=
      (congrArg q Polynomial.coeff_C_zero).trans hq
    have hX₀ : P₀ Polynomial.X = 0 :=
      (congrArg q (Polynomial.coeff_X_zero (R := A))).trans (map_zero q)
    change P₀ (Polynomial.C t.val * Polynomial.X - Polynomial.C s.val) = 0
    rw [map_sub, map_mul, hCₛ, hX₀, mul_zero, sub_zero]
  let L : (P ⧸ K) →+* A ⧸ M := Ideal.Quotient.lift K P₀ (fun z h => hRel h)
  let R : B →+* A ⧸ M := L.comp E.symm.toRingHom
  have hRQ (p : P) : R (Q p) = P₀ p :=
    (congrArg L (E.symm_apply_apply (Ideal.Quotient.mk K p))).trans rfl
  have hRQconst (a : A) : R (algebraMap A B a) = q a :=
    (congrArg R (hC a)).symm.trans ((hRQ (Polynomial.C a)).trans
      (congrArg q Polynomial.coeff_C_zero))
  have hRy : R y = 0 :=
    (congrArg R hX).symm.trans ((hRQ Polynomial.X).trans
      ((congrArg q (Polynomial.coeff_X_zero (R := A))).trans (map_zero q)))
  have hQs : Function.Surjective Q := E.surjective.comp Ideal.Quotient.mk_surjective
  have hRker : R.ker = J := by
    apply le_antisymm
    · intro z hz
      obtain ⟨p,rfl⟩ := hQs z
      have hp : q (Polynomial.constantCoeff p) = 0 := (hRQ p).symm.trans hz
      have hpm : p.coeff 0 ∈ M := Ideal.Quotient.eq_zero_iff_mem.mp hp
      obtain ⟨a,ha⟩ := Ideal.mem_span_singleton'.mp hpm
      have hQconst : Q (Polynomial.C (p.coeff 0)) = (algebraMap A B a) * (u * y) := by
        calc
          _ = algebraMap A B (p.coeff 0) := hC _
          _ = algebraMap A B (a * s.val) := congrArg (algebraMap A B) ha.symm
          _ = algebraMap A B a * τ := map_mul _ _ _
          _ = _ := congrArg (fun z : B => algebraMap A B a * z) hτ.symm
      change Q p ∈ Ideal.span (Set.singleton y)
      refine Ideal.mem_span_singleton'.mpr ⟨Q p.divX + algebraMap A B a * u,?_⟩
      calc
        _ = Q p.divX * y + algebraMap A B a * (u * y) := by rw [add_mul, mul_assoc]
        _ = Q p.divX * Q Polynomial.X + Q (Polynomial.C (p.coeff 0)) :=
          congrArg₂ (fun a b : B => a + b)
            (congrArg (fun z : B => Q p.divX * z) hX.symm) hQconst.symm
        _ = Q (p.divX * Polynomial.X) + Q (Polynomial.C (p.coeff 0)) :=
          congrArg (fun z : B => z + Q (Polynomial.C (p.coeff 0))) (map_mul Q _ _).symm
        _ = Q (p.divX * Polynomial.X + Polynomial.C (p.coeff 0)) := (map_add Q _ _).symm
        _ = Q p := congrArg Q (Polynomial.divX_mul_X_add p)
    · apply Ideal.span_le.mpr
      intro z hz
      have hzy : z = y := Set.mem_singleton_iff.mp hz
      exact (congrArg R hzy).trans hRy
  have hRsurj : Function.Surjective R := by
    intro z
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective z
    exact ⟨algebraMap A B a,hRQconst a⟩
  let F : B ⧸ J ≃+* A ⧸ M :=
    (Ideal.quotEquivOfEq hRker.symm).trans (R.quotientKerEquivOfSurjective hRsurj)
  have hF (z : B) : F (Ideal.Quotient.mk J z) = R z := by
    simp only [F, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk,
      RingHom.quotientKerEquivOfSurjective_apply_mk]
  exact ⟨F, fun a => (hF _).trans (hRQconst a)⟩

end EPIPaperI.CobleSecondBlowupChart
