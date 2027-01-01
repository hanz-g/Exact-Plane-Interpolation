import BiranIIDouble
import BiranIIJetAction

/-! Substituting a directional arc into the Hasse jet of a function
    on a coordinate chart. -/
namespace BiranII
open Module LinearMap
noncomputable section
variable {K A : Type*} [Field K] [CharZero K] [CommRing A] [Algebra K A]
  (T : Frame K A) (q : K × K) (p : A →ₐ[K] K)

def translateIndex {r j : ℕ} (i : Fin (j+1)) (l : Fin (r+1)) : Fin (r+j+1) :=
  ⟨l.val+i.val, by omega⟩

theorem translate_rev {r j : ℕ} (i : Fin (j+1)) (l : Fin (r+1)) :
    (translateIndex i l).rev.val = l.rev.val + i.rev.val := by
  have h := rev_total (translateIndex i l)
  change l.val+i.val + (translateIndex i l).rev.val = r+j at h
  have := rev_total i
  have := rev_total l
  omega

theorem translate_injective {r j : ℕ} (i : Fin (j+1)) :
    Function.Injective (translateIndex (r := r) i) := by
  intro a b h
  exact Fin.ext (Nat.add_right_cancel (congrArg Fin.val h))

theorem jet_taylor (r j : ℕ) (a : A) (i : Fin (j+1)) :
    PowerSeries.coeff r (chartMove T p q (chartPartial T i.val i.rev.val a)) =
      hasseLayer q (r+j) j (chartTaylor T p (r+j) a) i := by
  rw [chart_binomial,homValue]
  change _ = ((∑ m : Fin (r+j+1),
    chartTaylor T p (r+j) a m • deltaJet q m.val m.rev.val j) : Layer K j) i
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply,smul_eq_mul,deltaJet]
  refine Fintype.sum_of_injective (translateIndex (r := r) i) (translate_injective i)
    (fun l => chartTaylor T p r (chartPartial T i.val i.rev.val a) l * q.1^l.val * q.2^l.rev.val)
    (fun m => chartTaylor T p (r+j) a m *
      (digit q.1 m.val i.val * digit q.2 m.rev.val i.rev.val)) ?_ ?_
  · intro m hm
    by_cases h : m.val < i.val
    · rw [digit_vanish _ h,zero_mul,mul_zero]
    · have h' : m.rev.val < i.rev.val := by
        by_contra! h'
        have := rev_total m
        have := rev_total i
        apply hm
        refine ⟨⟨m.val-i.val,by omega⟩,Fin.ext ?_⟩
        exact Nat.sub_add_cancel (by omega)
      rw [digit_vanish _ h',mul_zero,mul_zero]
  · intro l
    have e : chartTaylor T p r (chartPartial T i.val i.rev.val a) l =
        (((l.val+i.val).choose i.val : K) * (l.rev.val+i.rev.val).choose i.rev.val) *
          chartTaylor T p (r+j) a (translateIndex i l) := by
      change p (chartPartial T l.val l.rev.val (chartPartial T i.val i.rev.val a)) =
        _ * p (chartPartial T (translateIndex i l).val (translateIndex i l).rev.val a)
      rw [chart_double,map_smul,smul_eq_mul,translate_rev]
      rfl
    rw [e,translate_rev]
    change _ = _ * (digit q.1 (l.val+i.val) i.val * _)
    simp only [digit,Nat.add_sub_cancel]
    ring
end
end BiranII
