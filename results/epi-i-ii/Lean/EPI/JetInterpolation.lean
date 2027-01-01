import EPI.NumeratorInjection

/-! Interpolation modulo a principal ideal, including nonreduced rings.
The test points have pairwise unit differences. -/
namespace EPI.Roster.Direct
open EPI.Sextic.Sample EPI.Roster.Rect EPI.Roster.Transform Polynomial
noncomputable section
set_option autoImplicit false
variable {S : Type*} [CommRing S] {q : ℕ}

theorem determined (u : Fin (q+1) → S) (sep : ∀ i j, i ≠ j → IsUnit (u i - u j))
    {f : S[X]} (h : f.natDegree ≤ q) (z : ∀ i, f.eval (u i) = 0) : f = 0 := by
  by_contra n
  have : Nontrivial S := by
    by_contra! hs
    exact n (Subsingleton.elim _ _)
  have d : (∏ i, (X - C (u i))) ∣ f := by
    refine Finset.prod_dvd_of_coprime ?_ (fun i _ => dvd_iff_isRoot.mpr (z i))
    exact fun i _ j _ ne => isCoprime_X_sub_C_of_isUnit_sub (sep i j ne)
  have deg := (monic_prod_X_sub_C u _).natDegree_le_of_dvd n d
  rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C (u i))] at deg
  simp only [natDegree_X_sub_C,Finset.sum_const,smul_eq_mul,mul_one,Finset.card_univ,
    Fintype.card_fin] at deg
  omega

theorem interpolate_dvd (u : Fin (q+1) → S) (sep : ∀ i j, i ≠ j → IsUnit (u i - u j))
    {f : S[X]} {P : S} (h : f.natDegree ≤ q) (z : ∀ i, P ∣ f.eval (u i)) : C P ∣ f := by
  let R := Ideal.Quotient.mk (Ideal.span {P})
  have e : f.map R = 0 := by
    apply determined (R ∘ u) _ (natDegree_map_le.trans h)
    · intro i
      rw [Function.comp_apply,eval_map_apply]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (z i))
    intro i j ne
    simpa only [Function.comp_apply,map_sub] using (sep i j ne).map R
  rw [C_dvd_iff_dvd_coeff]
  intro i
  have v := congrArg (fun p => p.coeff i) e
  rw [coeff_map,coeff_zero] at v
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp v)

variable (K : Type*) [Field K] [CharZero K]

def sample (i : Fin (q+1)) : K := (i.val+1 : ℕ)

theorem sample_ne (i : Fin (q+1)) : sample K i ≠ 0 := by
  unfold sample
  exact Nat.cast_ne_zero.mpr (by omega)

theorem sample_inj : Function.Injective (sample (q := q) K) :=
  fun _ _ h => Fin.ext (Nat.succ.inj (Nat.cast_injective h))

def fiberAt (i : Fin (q+1)) : K[X] := X^2 + C (sample K i)⁻¹

theorem fiber_sep (i j : Fin (q+1)) (ne : i ≠ j) :
    IsUnit (fiberAt K i - fiberAt K j) := by
  rw [fiberAt,fiberAt,add_sub_add_left_eq_sub,← map_sub]
  exact (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr
    (inv_injective.ne ((sample_inj K).ne ne)))).map C

end
end EPI.Roster.Direct
