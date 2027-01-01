import EPIPaperIActualTwistedCoarsePieces
import EPIPaperIActualTwistedCyclicAction

/-! Finite canonical normal form of the ACTUAL invariant subring of
K[[x,w]] for the opposite cyclic action: coefficients are in
K[[u,v]], u=x^m,v=w^m, on the literal parameter powers 1,π,...,π^(m-1). -/
namespace EPI.Incidence.Coble.TwistedNode
noncomputable section
set_option autoImplicit false
open Finsupp
open scoped BigOperators
variable {K : Type*} [Field K]

private theorem nodeIndex_all' (i : Fin 2) : nodeIndex i = 1 := by
  fin_cases i <;> simp [nodeIndex]

private theorem diagonal_residue {m : ℕ} (k : Fin m)
    (e : Fin 2 →₀ ℕ) (i : Fin 2) :
    (k.val • nodeIndex + m • e) i % m = k.val := by
  rw [Finsupp.add_apply, Finsupp.nsmul_apply, Finsupp.nsmul_apply,
    nodeIndex_all', nsmul_eq_mul, nsmul_eq_mul, Nat.cast_id, Nat.cast_id, mul_one,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt k.isLt]

def coarseSum (m : ℕ) (hm : m ≠ 0) (a : Fin m → CompletedChart K) :
    CompletedChart K :=
  ∑ k : Fin m, coarsePiece m hm k.val (a k)

theorem coarse_sum_read {m : ℕ} (hm : m ≠ 0)
    (a : Fin m → CompletedChart K) (k : Fin m) (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff (k.val • nodeIndex + m • e) (coarseSum m hm a) =
      MvPowerSeries.coeff e (a k) := by
  classical
  rw [coarseSum, map_sum, Finset.sum_eq_single k]
  · exact coarse_piece_read m hm k.val (a k) e
  · intro j _ hj
    apply coarse_piece_wrong_residue m hm j.isLt _ _ 0
    rw [diagonal_residue k e 0]
    intro h
    exact hj (Fin.ext h.symm)
  · intro hk
    exact (hk (Finset.mem_univ k)).elim

theorem coarse_sum_wrong {m : ℕ} (hm : m ≠ 0)
    (a : Fin m → CompletedChart K) (d : Fin 2 →₀ ℕ)
    (hd : d 0 % m ≠ d 1 % m) :
    MvPowerSeries.coeff d (coarseSum m hm a) = 0 := by
  classical
  rw [coarseSum, map_sum]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : d 0 % m = k.val
  · apply coarse_piece_wrong_residue m hm k.isLt _ _ 1
    intro h
    exact hd (hk.trans h.symm)
  · exact coarse_piece_wrong_residue m hm k.isLt _ _ 0 hk

theorem coarse_sum_injective {m : ℕ} (hm : m ≠ 0) :
    Function.Injective (coarseSum (K:=K) m hm) := by
  intro a b e
  funext k
  apply MvPowerSeries.ext
  intro d
  exact (coarse_sum_read hm a k d).symm.trans
    ((congrArg (fun f : CompletedChart K =>
      MvPowerSeries.coeff (k.val • nodeIndex + m • d) f) e).trans
        (coarse_sum_read hm b k d))

/-- The finite coarse basis is both spanning and independent, and
the coefficient map is the actual coefficient along x,w. -/
theorem coarse_invariant_normal_form {ξ : K} {m : ℕ}
    (h : IsPrimitiveRoot ξ m) (hm : m ≠ 0) (f : CompletedChart K) :
    cyclicAction ξ f = f ↔
      ∃! a : Fin m → CompletedChart K, f = coarseSum m hm a := by
  classical
  constructor
  · intro hf
    have hs := (cyclic_invariant_coefficients h hm f).mp hf
    let a : Fin m → CompletedChart K := fun k d =>
      MvPowerSeries.coeff (k.val • nodeIndex + m • d) f
    have ha : f = coarseSum m hm a := by
      apply MvPowerSeries.ext
      intro d
      by_cases hd : d 0 % m = d 1 % m
      · let k : Fin m := ⟨d 0 % m, Nat.mod_lt _ (Nat.pos_of_ne_zero hm)⟩
        have hk : ∀ i : Fin 2, d i % m = k.val := by
          intro i
          fin_cases i
          · rfl
          · exact hd.symm
        rw [coarseSum, map_sum, Finset.sum_eq_single k]
        · rw [coarse_piece_read_residue m hm k.val (a k) d hk]
          change MvPowerSeries.coeff d f =
            MvPowerSeries.coeff (k.val • nodeIndex + m • coarseIndex m d) f
          exact congrArg (fun e : Fin 2 →₀ ℕ => MvPowerSeries.coeff e f)
            (coarse_index_decomposition m k.val d hk)
        · intro j _ hj
          apply coarse_piece_wrong_residue m hm j.isLt _ _ 0
          rw [hk 0]
          intro he
          exact hj (Fin.ext he.symm)
        · intro hk'
          exact (hk' (Finset.mem_univ k)).elim
      · rw [hs d hd, coarse_sum_wrong hm a d hd]
    exact ⟨a,ha,fun b hb => coarse_sum_injective hm (hb.symm.trans ha)⟩
  · rintro ⟨a,ha,_⟩
    apply (cyclic_invariant_coefficients h hm f).mpr
    intro d hd
    rw [ha]
    exact coarse_sum_wrong hm a d hd

end
end EPI.Incidence.Coble.TwistedNode
