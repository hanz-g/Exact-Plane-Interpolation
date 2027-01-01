import EPINativeGenericMovingMember
import EPINativeGenericMovingMemberFraction
import Mathlib.Algebra.MvPolynomial.Equiv

/-! The original affine X0 chart has exactly two polynomial variables.
The existing primitive and fraction-localization theorems are reused
unchanged. Only the variable swap is generalized to a finite number of
affine coordinates; the public conclusion is the literal generic section,
with its actual parameter scalars in the fraction field. -/
namespace EPI.NativeGenericAffineMember
open MvPolynomial Finset
open EPI.NativeGenericMovingMember
set_option autoImplicit false
noncomputable section
universe u
variable (k : Type u) [Field k] (m n : ℕ)

private def affineSwap :
    MvPolynomial (Fin n) (MvPolynomial (Fin m) k) ≃ₐ[k]
      MvPolynomial (Fin m) (MvPolynomial (Fin n) k) :=
  ((sumAlgEquiv k (Fin n) (Fin m)).symm.trans
    (renameEquiv k (Equiv.sumComm (Fin n) (Fin m)))).trans
      (sumAlgEquiv k (Fin m) (Fin n))

private def affineEmbed :
    MvPolynomial (Fin m) k →ₐ[k] MvPolynomial (Fin m) (MvPolynomial (Fin n) k) :=
  MvPolynomial.mapAlgHom (Algebra.ofId k (MvPolynomial (Fin n) k))

private def affineParameterZero :
    MvPolynomial (Fin m) (MvPolynomial (Fin n) k) →ₐ[k] MvPolynomial (Fin m) k :=
  MvPolynomial.mapAlgHom (R := k) (aeval fun _ : Fin n => (0 : k))

private theorem swap_X (i : Fin n) :
    affineSwap k m n (X i) = C (X i) := by
  simp [affineSwap]

private theorem swap_C (q : MvPolynomial (Fin m) k) :
    affineSwap k m n (C q) = affineEmbed k m n q := by
  let c : MvPolynomial (Fin m) k →ₐ[k] MvPolynomial (Fin n) (MvPolynomial (Fin m) k) :=
    IsScalarTower.toAlgHom k (MvPolynomial (Fin m) k) (MvPolynomial (Fin n) (MvPolynomial (Fin m) k))
  have h : (affineSwap k m n).toAlgHom.comp c = affineEmbed k m n := by
    apply MvPolynomial.algHom_ext
    intro j
    change affineSwap k m n (C (X j)) = affineEmbed k m n (X j)
    simp [affineSwap,affineEmbed]
  exact AlgHom.congr_fun h q

private theorem swap_read
    (c₀ : MvPolynomial (Fin m) k) (c : Fin n → MvPolynomial (Fin m) k) :
    affineSwap k m n (affineMember c₀ c) =
      affineEmbed k m n c₀ + ∑ i, C (X i) * affineEmbed k m n (c i) := by
  classical
  simp only [affineMember, ← C_mul_X_eq_monomial, map_add, map_sum, map_mul,
    swap_C, swap_X]
  congr 1
  exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)

private theorem specialize_embed (q : MvPolynomial (Fin m) k) :
    affineParameterZero k m n (affineEmbed k m n q) = q := by
  have h : (affineParameterZero k m n).comp (affineEmbed k m n) =
      AlgHom.id k (MvPolynomial (Fin m) k) := by
    apply MvPolynomial.algHom_ext
    intro j
    change affineParameterZero k m n (affineEmbed k m n (X j)) = X j
    simp [affineParameterZero,affineEmbed]
  exact AlgHom.congr_fun h q

private theorem specialize_degree_le
    (q : MvPolynomial (Fin m) (MvPolynomial (Fin n) k)) :
    (affineParameterZero k m n q).totalDegree ≤ q.totalDegree := by
  let ev : MvPolynomial (Fin n) k →ₐ[k] k := aeval fun _ : Fin n => (0 : k)
  have hmap : affineParameterZero k m n q = MvPolynomial.map ev.toRingHom q := rfl
  rw [hmap]
  unfold MvPolynomial.totalDegree
  exact Finset.sup_mono (f := fun s : Fin m →₀ ℕ => s.sum fun _ e => e)
    (support_map_subset ev.toRingHom q)

private theorem embed_fraction (q : MvPolynomial (Fin m) k) :
    MvPolynomial.map (algebraMap (MvPolynomial (Fin n) k) (FractionRing (MvPolynomial (Fin n) k)))
      (affineEmbed k m n q) =
      MvPolynomial.map (algebraMap k (FractionRing (MvPolynomial (Fin n) k))) q := by
  change MvPolynomial.map
    (algebraMap (MvPolynomial (Fin n) k) (FractionRing (MvPolynomial (Fin n) k)))
      (MvPolynomial.map (algebraMap k (MvPolynomial (Fin n) k)) q) = _
  rw [MvPolynomial.map_map, ← IsScalarTower.algebraMap_eq k (MvPolynomial (Fin n) k)
    (FractionRing (MvPolynomial (Fin n) k))]

/-- The genuine primitive affine generic polynomial in the original
coordinate ring, now over its parameter fraction field. In particular
m=2 is the actual original affine chart, with no third variable. -/
theorem actual_generic_affine_member_fraction_irreducible
    (c₀ : MvPolynomial (Fin m) k) (c : Fin n → MvPolynomial (Fin m) k)
    (h₀ : 0 < c₀.totalDegree) (h : ∃ i, c i ≠ 0)
    (hPrim : ∀ r : MvPolynomial (Fin m) k, r ∣ c₀ → (∀ i, r ∣ c i) → IsUnit r) :
    Irreducible
      (MvPolynomial.map (algebraMap k (FractionRing (MvPolynomial (Fin n) k))) c₀ +
        ∑ i : Fin n,
          C (algebraMap (MvPolynomial (Fin n) k) (FractionRing (MvPolynomial (Fin n) k)) (X i)) *
            MvPolynomial.map (algebraMap k (FractionRing (MvPolynomial (Fin n) k))) (c i)) := by
  classical
  let q : MvPolynomial (Fin m) (MvPolynomial (Fin n) k) :=
    affineSwap k m n (affineMember c₀ c)
  have hRead : q = affineEmbed k m n c₀ + ∑ i, C (X i) * affineEmbed k m n (c i) :=
    swap_read k m n c₀ c
  have hz : affineParameterZero k m n q = c₀ := by
    rw [hRead]
    have he (i : Fin n) : affineParameterZero k m n (C (X i)) = 0 := by
      simp [affineParameterZero]
    simp [specialize_embed, he]
  have hdeg : (affineParameterZero k m n q).totalDegree ≤ q.totalDegree :=
    specialize_degree_le k m n q
  rw [hz] at hdeg
  have hi : Irreducible q :=
    (MulEquiv.irreducible_iff (affineSwap k m n).toRingEquiv.toMulEquiv).mpr
      (affineMember_irreducible c₀ c h hPrim)
  have hp := (prime_map_fraction_of_positive_degree (MvPolynomial (Fin n) k)
    (FractionRing (MvPolynomial (Fin n) k)) q hi.prime (h₀.trans_le hdeg)).irreducible
  rw [hRead] at hp
  simpa only [map_add, map_sum, map_mul, MvPolynomial.map_C, embed_fraction] using hp

end
end EPI.NativeGenericAffineMember
