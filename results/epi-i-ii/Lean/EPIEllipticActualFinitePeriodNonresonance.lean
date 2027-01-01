import EPIEllipticModelDeterminants
import EPI.IncidenceGlobal

/-! I §10.3–4: the actual old marked scalar for equal multiplicities is
exactly w^(73m−23d−2n), independently of the label permutation. Transport
the already checked p-adic Clean and infinite-order statements to the
same field of definition, rejecting both singleton signs and both
bounded double-run signs. No numerical test is repeated. -/
namespace EPI.Elliptic
noncomputable section
set_option autoImplicit false
open Finset
open EPI.Incidence EPI.Incidence.Coble EPI.Incidence.Marked
open EPI.Mixed
open scoped Classical

theorem actual_equal_scalar_linearJ (d m n : ℤ) (σ : Fin 9 → Fin 9) :
    scalar ((d,fun _ => m):Div) n σ = w ^ EPI.Tail.linearJ d m n := by
  have hx : (numbers ((d,fun _ => m):Div)).x = 19*m-6*d := by
    rw [first_identity,k_formula]
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  rw [scalar_formula ((d,fun _ => m):Div) n m σ,hx]
  simp only [sub_self,zpow_zero,prod_const_one,mul_one]
  congr 1
  unfold EPI.Tail.linearJ
  ring

theorem actual_model_period_order (n : ℕ) (hn : 0 < n) : w^n ≠ 1 :=
  Marked.period_order (RingHom.id FieldOfDefinition) n hn

theorem actual_model_clean_iff (d m b : ℤ) :
    EPI.Period.Clean w d m b ↔ EPI.Period.Clean Marked.w d m b :=
  Marked.clean_iff (RingHom.id FieldOfDefinition) d m b

theorem actual_model_period_nonresonant {d m : ℤ} {n : ℕ}
    (σ : Fin 9 → Fin 9) {A X : Fld}
    (hJ : 3 ≤ EPI.Tail.linearJ d m (n:ℤ))
    (hc : ¬ EPI.Period.Bad w d m (n:ℤ))
    (ha : A^2 = scalar ((d,fun _ => m):Div) n σ ^2)
    (hx : X^2 = traceParam^2) :
    A ≠ 0 ∧ A^2 ≠ 1 ∧ A^2 ≠ -1 ∧
      ∀ B : ℕ, n ≤ B → 4*B ≤ (n+1)^2 →
        ¬(2+(A^2+(A⁻¹)^2) = (B:Fld)*X^2 ∨
          2-(A^2+(A⁻¹)^2) = (B:Fld)*X^2) := by
  let j := (EPI.Tail.linearJ d m (n:ℤ)).natAbs
  have hj : (j:ℤ) = EPI.Tail.linearJ d m (n:ℤ) :=
    Int.natAbs_of_nonneg (by omega)
  have hScalar : scalar ((d,fun _ => m):Div) n σ = w^j := by
    rw [actual_equal_scalar_linearJ,← hj,zpow_natCast]
  have hA : A^2 = (w^2)^j := by
    rw [ha,hScalar,← pow_mul,Nat.mul_comm j 2,pow_mul]
  have hI : (A⁻¹)^2 = ((w⁻¹)^2)^j := by
    calc
      (A⁻¹)^2 = (A^2)⁻¹ := inv_pow _ _
      _ = ((w^2)^j)⁻¹ := congrArg Inv.inv hA
      _ = ((w^2)⁻¹)^j := (inv_pow _ _).symm
      _ = ((w⁻¹)^2)^j := congrArg (fun x : Fld => x^j) (inv_pow _ _).symm
  have h4 : w^(4*j) = (A^2)^2 := by
    rw [hA,← pow_mul,← pow_mul]
    congr 1
    omega
  have hPeriod : w^(4*j) ≠ 1 :=
    actual_model_period_order _ (by omega)
  refine ⟨?_,?_,?_,?_⟩
  · intro h
    rw [h,show (0:Fld)^2=0 by norm_num] at hA
    exact pow_ne_zero _ (pow_ne_zero _ w_ne) hA.symm
  · intro h
    apply hPeriod
    rw [h4,h,one_pow]
  · intro h
    apply hPeriod
    rw [h4,h]
    norm_num
  · intro B hB hU eq
    apply hc
    unfold EPI.Period.Bad EPI.Period.Exceptional
    refine ⟨B,hB,hU,?_⟩
    rw [hA,hI,hx] at eq
    exact eq

end
end EPI.Elliptic
