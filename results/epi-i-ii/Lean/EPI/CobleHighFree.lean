import EPI.CobleLines

/-! Effective generation by ordinary linear forms, with a single explicit bound for all points and directions. -/
namespace EPI.Incidence.Coble
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial
variable {K : Type*} [Field K] {v : Ten → K × K} {a b : Div}

variable {f g : R K} {z : Div}

open EPI.Leading

open EPI.Incidence.Coble.Torsion
variable {d : ℕ}

theorem Nonnegative.lines (h : Nonnegative a) (s : (∑ i, a.2 i) ≤ a.1) :
    a = (a.1-∑ i, a.2 i).toNat • plane + ∑ i, (a.2 i).toNat • lineClass i := by
  refine Prod.ext ?_ (funext fun j => ?_)
  · simp [Prod.fst_sum,plane,lineClass,Int.toNat_of_nonneg (sub_nonneg.mpr s),
      Int.toNat_of_nonneg (h.2 _)]
  simp [Prod.snd_sum,plane,lineClass,mul_ite]
  exact h.2 j

theorem Nonnegative.generate (h : Nonnegative a) (s : (∑ i, a.2 i) ≤ a.1)
    (t : Function.Injective v) : Generated v a := by
  rw [h.lines s]
  exact ((Generated.plane v).multiple _).add
    (Generated.sum _ fun i _ => (Generated.line t i).multiple _)

theorem Nonnegative.multiple (h : Nonnegative a) (k : ℕ) : Nonnegative (k • a) := by
  refine ⟨multiple_degree h.1 k,fun i => ?_⟩
  rw [Prod.smul_snd,Pi.smul_apply,nsmul_eq_mul]
  exact mul_nonneg (Int.natCast_nonneg _) (h.2 i)

theorem Nonnegative.twisted (h : Nonnegative a) (d : ℕ) : Nonnegative (twist a d) :=
  ⟨twist_degree _ _ h.1,h.2⟩

theorem high_free (h : Nonnegative a) (t : Function.Injective v)
    (s : (∑ i, a.2 i).toNat ≤ d) : Generated v (twist a d) := by
  apply (h.twisted d).generate _ t
  change (∑ i, a.2 i) ≤ a.1+d
  have := h.1
  omega

end
end EPI.Incidence.Coble
