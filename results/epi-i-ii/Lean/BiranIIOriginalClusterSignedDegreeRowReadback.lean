import BiranIIOriginalClusterSignedDegreeRows
import EPI.EndpointPolynomial

/-! The actual signed all-degree row now has a literal polynomial
Euler and H¹ readback on its SAME native line. The clipped order −1
has zero signed quadratic contribution; its Picard order itself
is never clipped. The upper endpoint's private exact length
calculation is reused solely to identify the Euler integer at all
degrees, without its positive-vanishing hypothesis. -/
namespace BiranII.OriginalClusterSignedDegreeRowReadback
open AlgebraicGeometry CategoryTheory Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.LineBundleClass TauCeti.AlgebraicGeometry.Chow
open EPIOneMarkedRees EPI.Quartet EPI.Quartet.Cluster EPI.Quartet.Criteria
open EPI.Endpoint EPI.Collision
open TopologicalSpace
open BiranII BiranII.OriginalClusterSignedDegreeRows
open scoped AlgebraicGeometry BigOperators TensorProduct
set_option autoImplicit false
noncomputable section
universe u w z
variable {I : Type w} [Fintype I] {J : Type z} [Fintype J]

private theorem actual_row_double_clipped_length
    (n : I → ℕ) (nV : J → ℕ) (nH : J × Fin 3 → ℤ) (hn : ∀ r, -1 ≤ nH r) :
    let n₁ : I ⊕ J → ℕ := Sum.elim n nV
    let w (j : J) : Orders := ⟨nV j,(nH (j,0)).toNat,(nH (j,1)).toNat,(nH (j,2)).toNat⟩
    2 * (BiranII.jetLength (EPI.Quartet.Criteria.vector n w) : ℤ) =
      (∑ i, (n₁ i : ℤ)*((n₁ i : ℤ)+1)) + ∑ r, nH r * (nH r+1) := by
  intro n₁ w
  have hTri (a : ℕ) : (2 : ℤ) * (BiranII.tri a : ℤ) = (a : ℤ)*((a : ℤ)+1) := by
    exact_mod_cast BiranII.tri_double a
  have hNear (r : J × Fin 3) :
      ((nH r).toNat : ℤ) * (((nH r).toNat : ℤ)+1) = nH r * (nH r+1) := by
    by_cases hr : 0 ≤ nH r
    · rw [Int.toNat_of_nonneg hr]
    · have he : nH r = -1 := by have hh := hn r; omega
      rw [he]
      norm_num
  rw [EPI.Quartet.Criteria.new_length]
  simp only [BiranII.jetLength,EPI.Quartet.Criteria.charges,w,Nat.cast_add,Nat.cast_sum,mul_add,
    Finset.mul_sum,hTri,hNear,Fintype.sum_sum_type,Fintype.sum_prod_type,n₁,Sum.elim_inl,
    Sum.elim_inr,Fin.sum_univ_three,Finset.sum_add_distrib]
  ring


variable {k : Type u} [Field k] [CharZero k]

theorem actual_signed_degree_row_polynomial_readback
    {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of k))]
    [IsIntegral X] [IsNoetherian X] [X.IsProjectiveOver k]
    [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
    (p : I ⊕ J → k × k) (o : J → Cluster k)
    (n : I → ℕ) (nV : J → ℕ) (nH : J × Fin 3 → ℤ) (hn : ∀ r, -1 ≤ nH r)
    (hdim : topologicalKrullDim X ≤ 2) (C : LineBundleClass X)
    (N : ℝ → (I ⊕ J → ℝ) → (J × Fin 3 → ℝ) →
      ℝ ⊗[ℤ] Additive (LineBundleClass X))
    (D : ℕ) (M : InvertibleSheaf X)
    (hRow : ActualSignedDegreeRow p o n nV nH hdim C N D M) :
    let w (j : J) : Orders := ⟨nV j,(nH (j,0)).toNat,(nH (j,1)).toNat,(nH (j,2)).toNat⟩
    let F := EPI.Endpoint.dimensions p n o w (D+1)
    let L := BiranII.jetLength (EPI.Quartet.Criteria.vector n w)
    Module.finrank k Γ(M.obj,⊤) = F ∧
    Scheme.Modules.eulerCharBelow k X M.obj 2 = (BiranII.tri (D+1) : ℤ)-(L : ℤ) ∧
    Module.finrank k (Cohomology M.obj 1) = F+L-BiranII.tri (D+1) := by
  classical
  intro w F L
  unfold ActualSignedDegreeRow at hRow
  obtain ⟨_hClass,_hFrame,⟨E⟩,_hFin,_hHigher,hχ,_hNeg,_hPos⟩ := hRow
  have hRank : Module.finrank k Γ(M.obj,⊤) = F := E.finrank_eq
  have hCost : 2*(L : ℤ) =
      (∑ i : I ⊕ J, ((Sum.elim n nV : I ⊕ J → ℕ) i : ℤ) *
        (((Sum.elim n nV : I ⊕ J → ℕ) i : ℤ)+1)) +
      ∑ r, nH r*(nH r+1) := actual_row_double_clipped_length n nV nH hn
  have hChoose : ((D+2).choose 2 : ℤ) = (BiranII.tri (D+1) : ℤ) := by
    have h₁ : 2 * (D+2).choose 2 = (D+2)*(D+1) :=
      (Nat.two_mul_choose_two (D+2)).trans
        (congrArg (fun x : ℕ => (D+2)*x) (by omega))
    have h₂ : 2 * BiranII.tri (D+1) = (D+2)*(D+1) := by
      rw [BiranII.tri_double]
      ring
    exact_mod_cast (show (D+2).choose 2 = BiranII.tri (D+1) by omega)
  have hEuler : Scheme.Modules.eulerCharBelow k X M.obj 2 =
      (BiranII.tri (D+1) : ℤ)-(L : ℤ) := by
    rw [hChoose] at hχ
    linarith only [hχ,hCost]
  have hZero := (cohomologyZeroBaseLinearEquiv k X M.obj).finrank_eq
  refine ⟨hRank,hEuler,?_⟩
  have hE := hEuler
  rw [eulerCharBelow_two] at hE
  omega

end
end BiranII.OriginalClusterSignedDegreeRowReadback
