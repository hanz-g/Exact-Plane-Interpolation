import BiranIINativeFixedBaseTranscendenceEquiv
import Mathlib.SetTheory.Cardinal.Arithmetic

/-! Two finite algebraically independent actual coordinate rosters over the
same countable coefficient field lie in the same base-fixing orbit. The
fields may differ, provided their cardinalities agree. -/
namespace BiranII.NativeCountableIndependentOrbit
set_option autoImplicit false
noncomputable section
universe u
open Cardinal
open scoped Cardinal

theorem actual_countable_independent_orbit
    (R K L : Type u) [Field R] [Field K] [Field L]
    [Algebra R K] [Algebra R L] [Countable R]
    [IsAlgClosed K] [IsAlgClosed L] [Uncountable K]
    (hKL : #K = #L) (J : Type u) [Finite J]
    (a : J → K) (b : J → L)
    (ha : AlgebraicIndependent R a) (hb : AlgebraicIndependent R b) :
    ∃ f : K ≃ₐ[R] L, ∀ j : J, f (a j) = b j := by
  classical
  have ha' : AlgebraicIndepOn R id (Set.range a) := ha.coe_range
  have hb' : AlgebraicIndepOn R id (Set.range b) := hb.coe_range
  obtain ⟨s, hsa, hs⟩ := exists_isTranscendenceBasis_superset ha'
  obtain ⟨t, htb, ht⟩ := exists_isTranscendenceBasis_superset hb'
  have hR : #R ≤ ℵ₀ := Cardinal.mk_le_aleph0
  have hK : ℵ₀ < #K := Cardinal.aleph0_lt_mk
  have hL : ℵ₀ < #L := hKL ▸ hK
  have hsc : #K = #s :=
    IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt'
      ((↑) : s → K) hs hR hK
  have htc : #L = #t :=
    IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt'
      ((↑) : t → L) ht hR hL
  have hss : ℵ₀ < #s := hsc ▸ hK
  have htt : ℵ₀ < #t := htc ▸ hL
  let _ : Infinite s := Cardinal.aleph0_le_mk_iff.1 (le_of_lt hss)
  let _ : Infinite t := Cardinal.aleph0_le_mk_iff.1 (le_of_lt htt)
  let i : J → s := fun j => ⟨a j, hsa ⟨j, rfl⟩⟩
  let j' : J → t := fun j => ⟨b j, htb ⟨j, rfl⟩⟩
  have hi : Function.Injective i := fun _ _ h =>
    ha.injective (congrArg (fun x : s => (x : K)) h)
  have hj : Function.Injective j' := fun _ _ h =>
    hb.injective (congrArg (fun x : t => (x : L)) h)
  have hri : #(Set.range i) < #s :=
    (Cardinal.mk_range_le (f := i)).trans_lt ((Cardinal.mk_lt_aleph0 J).trans hss)
  have hrj : #(Set.range j') < #t :=
    (Cardinal.mk_range_le (f := j')).trans_lt ((Cardinal.mk_lt_aleph0 J).trans htt)
  have hc : #((Set.range i)ᶜ : Set s) = #((Set.range j')ᶜ : Set t) := calc
    _ = #s := Cardinal.mk_compl_of_infinite _ hri
    _ = #K := hsc.symm
    _ = #L := hKL
    _ = #t := htc
    _ = _ := (Cardinal.mk_compl_of_infinite _ hrj).symm
  obtain ⟨eC⟩ := Cardinal.eq.1 hc
  let eR : Set.range i ≃ Set.range j' :=
    (Equiv.ofInjective i hi).symm.trans (Equiv.ofInjective j' hj)
  let e : s ≃ t :=
    (Equiv.Set.sumCompl (Set.range i)).symm.trans
      ((Equiv.sumCongr eR eC).trans (Equiv.Set.sumCompl (Set.range j')))
  have he (j : J) : e (i j) = j' j := by
    have hmem : i j ∈ Set.range i := ⟨j, rfl⟩
    change (Equiv.Set.sumCompl (Set.range j'))
      ((Equiv.sumCongr eR eC) ((Equiv.Set.sumCompl (Set.range i)).symm (i j))) = _
    rw [Equiv.Set.sumCompl_symm_apply_of_mem hmem]
    change (eR ⟨i j, hmem⟩ : t) = j' j
    simp [eR]
  obtain ⟨f, hf⟩ :=
    BiranII.NativeFixedBaseTranscendenceEquiv.actual_fixed_base_transcendence_equiv
      R K L ((↑) : s → K) ((↑) : t → L) hs ht e
  refine ⟨f, fun j => ?_⟩
  calc
    f (a j) = f ((i j : s) : K) := rfl
    _ = ((e (i j) : t) : L) := hf (i j)
    _ = b j := congrArg (fun z : t => (z : L)) (he j)

theorem actual_countable_independent_automorphism
    (R K : Type u) [Field R] [Field K] [Algebra R K]
    [Countable R] [IsAlgClosed K] [Uncountable K]
    (J : Type u) [Finite J] (a b : J → K)
    (ha : AlgebraicIndependent R a) (hb : AlgebraicIndependent R b) :
    ∃ f : K ≃ₐ[R] K, ∀ j : J, f (a j) = b j :=
  actual_countable_independent_orbit R K K rfl J a b ha hb

end
end BiranII.NativeCountableIndependentOrbit
