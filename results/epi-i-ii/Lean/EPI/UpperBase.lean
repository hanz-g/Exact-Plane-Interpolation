import EPI.UpperFiber

/-! When P ≥ 19 the matching conditions alone cost ten times H+1.
Recover a solution from ten first branches and the tail in z-degree. -/
namespace EPI.Roster.Upper
open EPI.Sextic.Sample EPI.Roster.Rect EPI.Roster.Transform Polynomial
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
open Matrix Module LinearMap

variable {K : Type*} [Field K] {H P : ℕ}
variable {A B D : Contact → K}

abbrev Data (K : Type*) (H P : ℕ) :=
  ((Fin 5 × Fin 2) × Fin (H+1) → K) × (Fin (H+1) × Fin (P-19) → K)

def samples (A B D : Contact → K) (H P : ℕ) :
    (Col H P → K) →ₗ[K] Data K H P where
  toFun v := (fun i => (J A B D v (i.1.1,i.1.2,false)).coeff i.2.val,
    fun i => ((encode v).coeff (i.2.val+20)).coeff i.1.val)
  map_add' f g := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · simp only [J_coeff,Prod.fst_add,Pi.add_apply,mul_add,Finset.sum_add_distrib]
    · simp only [Prod.snd_add,Pi.add_apply,show encode (f+g) = encode f + encode g from
        map_add (encodeLinear K _ _) _ _,coeff_add]
  map_smul' c f := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · simp only [J_coeff,Prod.smul_fst,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ => ?_
      ring
    · simp only [Prod.smul_snd,Pi.smul_apply,RingHom.id_apply,show encode (c • f) = c • encode f from
        map_smul (encodeLinear K _ _) _ _,AddMonoidAlgebra.coeff_smul_apply]

theorem null_samples (v : Col H P → K) (z : samples A B D H P v = 0)
    (h : Matched A B D v H) : ∀ e, J A B D v e = 0 := by
  rintro ⟨g,i,t⟩
  refine cutoff (J_degree _ _ _ _ _) (by simp) ?_
  intro l hl
  rw [coeff_zero]
  have b : (J A B D v (g,i,false)).coeff l = 0 :=
    congrFun (congrArg Prod.fst z) ((g,i),⟨l,Nat.lt_succ_of_le hl⟩)
  cases t
  · exact b
  exact (h g i l hl).symm.trans b

theorem short_samples (v : Col H P → K) (z : samples A B D H P v = 0) :
    (encode v).natDegree ≤ 19 := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro j hj
  by_cases u : P < j
  · exact coeff_eq_zero_of_natDegree_lt ((encode_bounded v).1.trans_lt u)
  ext i
  rw [coeff_zero]
  by_cases b : H < i
  · exact coeff_eq_zero_of_natDegree_lt (((encode_bounded v).2 j).trans_lt b)
  have e : ((encode v).coeff (j-20+20)).coeff i = 0 :=
    congrFun (congrArg Prod.snd z) (⟨i,by omega⟩,⟨j-20,by omega⟩)
  rwa [show j-20+20 = j by omega] at e

theorem injective_samples [CharZero K] (reg : Regular A) (hb : ∀ e, B e ≠ 0)
    (hd : ∀ e, D e ≠ 0) (H P : ℕ) :
    Function.Injective ((samples A B D H P).comp (Space A B D H P 0 H).subtype) := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro v hv
  change samples A B D H P v.val = 0 at hv
  have z := null_samples v.val hv ((member reg _).mp v.property).2
  apply Subtype.ext
  apply encode_injective
  suffices encode v.val = 0 from this.trans (map_zero (encodeLinear K H P)).symm
  by_contra n
  have t := (natDegree_le_of_dvd (from_J reg hb hd v.val z) n).trans (short_samples _ hv)
  rw [zMap,coe_mapRingHom,natDegree_map,delta_degree] at t
  omega

theorem base_bound [CharZero K] (reg : Regular A) (hb : ∀ e, B e ≠ 0)
    (hd : ∀ e, D e ≠ 0) (H P : ℕ) (hp : 19 ≤ P) :
    finrank K (Space A B D H P 0 H) + 10*(H+1) ≤ (H+1)*(P+1) := by
  have g := LinearMap.finrank_le_finrank_of_injective (injective_samples reg hb hd H P)
  rw [finrank_prod,finrank_pi,finrank_pi] at g
  simp only [Fintype.card_prod,Fintype.card_fin] at g
  have e : P+1 = P-19+20 := by omega
  rw [e]
  nlinarith

end
end EPI.Roster.Upper
