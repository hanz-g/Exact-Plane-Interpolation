import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Algebra.Module.BigOperators

/-! The degree-one principal-cover contraction used to lift quotient
sections on an actual framed affine Rees arm. The common module is
typically the actual fraction ring (or the module over that ring). -/
open scoped BigOperators

namespace BiranII.AffinePrincipalPartition
universe u v w
set_option autoImplicit false

theorem native_principal_cover_partition_of_unity
    {R : Type u} [CommRing R] {ι : Type v} [Fintype ι]
    (s : ι → R) (hs : Ideal.span (Set.range s) = ⊤) (n : ℕ) :
    ∃ g : ι → R, ∑ j, g j * s j ^ n = 1 := by
  have hpow : Ideal.span (Set.range (fun j => s j ^ n)) = ⊤ := by
    have h : (fun x : R => x ^ n) '' Set.range s = Set.range (fun j => s j ^ n) := by
      apply Set.ext
      intro z
      constructor
      · rintro ⟨x, ⟨i,rfl⟩, hz⟩
        exact ⟨i,hz⟩
      · rintro ⟨i,hz⟩
        exact ⟨s i,⟨i,rfl⟩,hz⟩
    exact h ▸ Ideal.span_pow_eq_top _ hs n
  exact Ideal.mem_span_range_iff_exists_fun.mp ((Ideal.eq_top_iff_one _).mp hpow)

theorem native_principal_cover_contract_cocycle
    {R : Type u} [CommRing R] {F : Type w} [AddCommGroup F] [Module R F]
    {ι : Type v} [Fintype ι]
    (s : ι → R) (hs : Ideal.span (Set.range s) = ⊤)
    (A : ι → Submodule R F) (c : ι → ι → F)
    (hc : ∀ i j k, c i j + c j k = c i k)
    (hclear : ∀ i j, ∃ n : ℕ, (s j ^ n) • c i j ∈ A i) :
    ∃ d : ∀ i, A i, ∀ i j, (d i : F) - (d j : F) = c i j := by
  classical
  choose N hN using hclear
  let n := Finset.univ.sup (fun ij : ι × ι => N ij.1 ij.2)
  have hden (i j : ι) : (s j ^ n) • c i j ∈ A i := by
    have hle : N i j ≤ n := Finset.le_sup (f := fun ij : ι × ι => N ij.1 ij.2)
      (Finset.mem_univ (i,j))
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hle
    rw [hd, pow_add, mul_comm, mul_smul]
    exact (A i).smul_mem _ (hN i j)
  obtain ⟨g,hg⟩ := native_principal_cover_partition_of_unity s hs n
  let d (i : ι) : A i := ⟨∑ j, g j • ((s j ^ n) • c i j),
    (A i).sum_mem (fun j _ => (A i).smul_mem _ (hden i j))⟩
  refine ⟨d,?_⟩
  intro i j
  change (∑ k, g k • ((s k ^ n) • c i k)) -
    (∑ k, g k • ((s k ^ n) • c j k)) = c i j
  rw [← Finset.sum_sub_distrib]
  calc
    _ = ∑ k, (g k * s k ^ n) • c i j := by
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [← smul_sub, ← smul_sub, ← mul_smul]
      exact congrArg ((g k * s k ^ n) • ·) ((sub_eq_iff_eq_add).mpr ((hc i j k).symm))
    _ = (∑ k, g k * s k ^ n) • c i j := Finset.sum_smul.symm
    _ = c i j := by rw [hg, one_smul]

end BiranII.AffinePrincipalPartition
