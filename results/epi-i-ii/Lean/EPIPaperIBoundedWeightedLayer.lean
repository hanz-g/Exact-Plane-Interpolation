import EPIPaperIDegreePeeling
import EPIPaperIWeightedIndependence

/-! A homogeneous symbol of weight w is represented by plane
polynomials with the correct separate degrees for all slots. -/
namespace EPI.Incidence.Coble.TwoWeights
noncomputable section
set_option autoImplicit false
open EPIPaperI.ActualInitialWeightIdeals Bridge MvPolynomial
universe u
variable {K A : Type u} [Field K] [CommRing A] [IsDomain A]
variable {σ : A →+* K} {x t g : Bin A} {q w m n d : ℕ}

variable (ι : K →+* A) (hι : ∀ k, σ (ι k) = k)
  (P : Parameter (MvPolynomial.map σ) t)
  (hx : MvPolynomial.map σ x ≠ 0) (dx : x.totalDegree ≤ (MvPolynomial.map σ x).totalDegree)
include hι P hx dx

theorem bounded_layer (hq : 0 < q) (dg : g.totalDegree ≤ d)
    (h : g ∈ initialWeightIdeal x t q w)
    (lo : q*m ≤ w) (hi : w < q*(m+1)) :
    ∃ b : Fin (m+1) → Bin A,
      (∀ i, FitsDegree d (i.val * x.totalDegree) (b i)) ∧
      g - t^(w-q*m)*layer x t q b ∈ initialWeightIdeal x t q (w+1) := by
  induction w generalizing m g with
  | zero =>
    have hm : m = 0 := Nat.eq_zero_of_le_zero ((Nat.le_mul_of_pos_left _ hq).trans lo)
    subst m
    refine ⟨fun _ => g,fun i => .inr ?_,?_⟩
    · simpa using dg
    · simp [layer_zero]
  | succ w ih =>
    by_cases lt : q*m < w+1
    · obtain ⟨a,u,_,du,e,z⟩ := degree_peel ι hι P hx dx hq dg h
        (n := m+1) (by simpa using lt) hi.le
      obtain ⟨b,l,r⟩ := ih du z (Nat.le_of_lt_succ lt) (by omega)
      refine ⟨b,l,?_⟩
      rw [e,show w+1-q*m=w-q*m+1 by omega,pow_succ' t,mul_assoc,add_sub_assoc,← mul_sub]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (mem_pow x t q _ (m+1) hi))
        (times_parameter r)
    · have eq : q*m = w+1 := by omega
      cases m with
      | zero => simp at eq
      | succ m =>
        rw [Nat.mul_succ] at eq
        obtain ⟨a,u,da,du,e,z⟩ := degree_peel ι hι P hx dx hq dg h
          (n := m+1) (by simp; omega) (by rw [Nat.mul_succ,eq])
        obtain ⟨b,l,r⟩ := ih du z (m := m) (by omega) (by rw [Nat.mul_succ,eq];omega)
        refine ⟨Fin.snoc b a,fun j => ?_,?_⟩
        · refine Fin.lastCases ?_ (fun i => ?_) j
          · simpa only [Fin.snoc_last,Fin.val_last] using da
          · simpa only [Fin.snoc_castSucc,Fin.val_castSucc] using l i
        · have v := times_parameter r
          rw [mul_sub,← mul_assoc,← pow_succ',show w-q*m+1 = q by omega] at v
          rw [e,Nat.mul_succ,eq,Nat.sub_self,pow_zero,one_mul,layer_step]
          simp only [Fin.snoc_castSucc,Fin.snoc_last]
          convert v using 1
          abel

end
end EPI.Incidence.Coble.TwoWeights
