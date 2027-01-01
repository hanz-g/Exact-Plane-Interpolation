import EPI.PrincipalFamily
import BiranIIRenamePlane

/-!
Generic dimensions for arbitrary systems, including defective ones.
The number is intrinsic over ℤ and gives a lower bound in any characteristic.
-/
namespace EPIShared.ActualAtSitesMatrix
open BiranII LinearMap Module MarkedRankOpen
noncomputable section
set_option autoImplicit false
universe u
variable {ι K : Type*} [Field K]

open Classical in
def genericRank (n : ι → ℕ) (d : ℕ) : ℕ :=
  Nat.findGreatest (HasMinor n d) (tri d)

def genericDim (n : ι → ℕ) (d : ℕ) : ℕ :=
  tri d - genericRank n d

variable [Fintype ι]

theorem genericRank_minor (n : ι → ℕ) (d : ℕ) : HasMinor n d (genericRank n d) := by
  classical
  exact Nat.findGreatest_spec (Nat.zero_le _)
    (hasMinor_of_rank (n := n) (d := d) (0 : ι → ℚ × ℚ) (Nat.zero_le _))

omit [Fintype ι] in
theorem le_genericRank {n : ι → ℕ} {d r : ℕ} (h : HasMinor n d r) :
    r ≤ genericRank n d := by
  classical
  obtain ⟨_,c,_⟩ := id h
  have hc := Fintype.card_le_of_embedding c
  rw [Fintype.card_fin,card_column] at hc
  exact Nat.le_findGreatest hc h

theorem rank_le_genericRank (n : ι → ℕ) (p : ι → K × K) (d : ℕ) :
    finrank K (range (atSites n p d)) ≤ genericRank n d :=
  le_genericRank (hasMinor_of_rank p le_rfl)

theorem genericDim_le (n : ι → ℕ) (p : ι → K × K) (d : ℕ) :
    genericDim n d ≤ planeDim n p d := by
  have h := rank_add_planeDim n p d
  rw [rank_specialize] at h
  have := rank_le_genericRank n p d
  unfold genericDim
  omega

theorem genericRank_le_tri (n : ι → ℕ) (d : ℕ) : genericRank n d ≤ tri d := by
  obtain ⟨_,c,_⟩ := genericRank_minor n d
  simpa only [Fintype.card_fin,card_column] using Fintype.card_le_of_embedding c

theorem genericDim_iff (n : ι → ℕ) (p : ι → K × K) (d : ℕ) :
    planeDim n p d = genericDim n d ↔
      genericRank n d ≤ finrank K (range (atSites n p d)) := by
  have h := rank_add_planeDim n p d
  rw [rank_specialize] at h
  have := rank_le_genericRank n p d
  have := genericRank_le_tri n d
  unfold genericDim
  omega

/-- One integral tuple minimizes every kernel dimension in a finite family,
even after reduction outside finitely many primes. -/
theorem common_minimum {α : Type*} [Fintype α] (n : α → ι → ℕ) (d : α → ℕ) :
    ∃ (z : ι → ℤ × ℤ) (N : ℤ), N ≠ 0 ∧
      ∀ (L : Type u) [Field L], (N : L) ≠ 0 →
        Function.Injective (atIntegers L z) ∧
        ∀ a, planeDim (n a) (atIntegers L z) (d a) = genericDim (n a) (d a) := by
  obtain ⟨z,N,hN,h⟩ := common_integer_witness.{u} n d (fun a => genericRank (n a) (d a))
    (fun a => genericRank_minor _ _)
  refine ⟨z,N,hN,fun L _ hL => ⟨(h L hL).1,fun a => ?_⟩⟩
  exact (genericDim_iff _ _ _).mpr ((h L hL).2 a)

variable [CharZero K]

theorem minimum_open {α : Type*} [Fintype α] (n : α → ι → ℕ) (d : α → ℕ) :
    principalGood fun p : ι → K × K => Function.Injective p ∧
      ∀ a, planeDim (n a) p (d a) = genericDim (n a) (d a) := by
  classical
  choose rows cols good using fun a => genericRank_minor (n a) (d a)
  let M := fun a => ((universalMatrix ℤ (n a) (d a)).submatrix (rows a) (cols a)).det
  have hn : (∏ a, M a) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun a _ => good a
  obtain ⟨z,hz⟩ := exists_integerEval_ne_zero hn
  apply general_distinct
  refine ⟨MvPolynomial.map (Int.castRingHom K) (∏ a, M a),⟨atIntegers K z,?_⟩,?_⟩
  · change specialize (atIntegers K z) _ ≠ 0
    rw [specialize_atIntegers]
    exact Int.cast_ne_zero.mpr hz
  · intro p hp a
    change specialize p (∏ a, M a) ≠ 0 at hp
    rw [map_prod] at hp
    rw [genericDim_iff,← rank_specialize,le_rank_iff_minor]
    exact ⟨rows a,cols a,Finset.prod_ne_zero_iff.mp hp a (Finset.mem_univ _)⟩

theorem minimum_single (n : ι → ℕ) (d : ℕ) :
    principalGood fun p : ι → K × K => Function.Injective p ∧
      planeDim n p d = genericDim n d := by
  obtain ⟨P,hP,he⟩ := minimum_open (K := K) (fun _ : Unit => n) (fun _ => d)
  exact ⟨P,hP,fun p hp => ⟨(he p hp).1,(he p hp).2 ()⟩⟩

theorem minimum_exists (K : Type*) [Field K] [CharZero K] (n : ι → ℕ) (d : ℕ) :
    ∃ p : ι → K × K, Function.Injective p ∧ planeDim n p d = genericDim n d := by
  obtain ⟨_,⟨p,hp⟩,he⟩ := minimum_single (K := K) n d
  exact ⟨p,he p hp⟩

theorem minimum_all [Uncountable K] :
    ∃ p : ι → K × K, Function.Injective p ∧
      ∀ (n : ι → ℕ) (d : ℕ), planeDim n p d = genericDim n d := by
  classical
  let G := fun (a : (ι → ℕ) × ℕ) (p : ι → K × K) =>
    Function.Injective p ∧ planeDim a.1 p a.2 = genericDim a.1 a.2
  obtain ⟨p,h⟩ := countable_open G fun a => minimum_single a.1 a.2
  exact ⟨p,(h (0,0)).1,fun n d => (h (n,d)).2⟩

theorem genericDim_rename {κ : Type*} [Fintype κ] (e : κ ≃ ι) (n : ι → ℕ) (d : ℕ) :
    genericDim (n ∘ e) d = genericDim n d := by
  obtain ⟨p,_,hp⟩ := minimum_exists ℚ n d
  obtain ⟨q,_,hq⟩ := minimum_exists ℚ (n ∘ e) d
  apply le_antisymm
  · have h := genericDim_le (n ∘ e) (p ∘ e) d
    rw [planeDim,rename_ker] at h
    exact h.trans_eq hp
  · have h := genericDim_le ((n ∘ e) ∘ e.symm) (q ∘ e.symm) d
    rw [planeDim,rename_ker,Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id] at h
    exact h.trans_eq hq

end
end EPIShared.ActualAtSitesMatrix
