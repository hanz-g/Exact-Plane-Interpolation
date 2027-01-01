import EPIPaperISexticOriginalCobleOppositeSignedInverseGraph
import EPICobleOriginalGraphManuscriptColumns

/-! Literal manuscript columns: each unknown is the coefficient
of one bounded U_j in §13.2, with the actual P(-X)^[u−2j]_+.
The linear reconstruction is the genuine ordinary polynomial,
not a truncated replacement. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj Polynomial EPIPaperI.CobleWBranchSeries
open EPI.CobleWeightedPolynomialSubspace EPI.ProductTwistCoefficientBox
open scoped Polynomial BigOperators
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev PNeg := (originalCobleEulerAllBranchPolynomial K).comp (-Polynomial.X)

def originalCobleManuscriptGraphColumn (h p w : ℕ) (u₀ : ℤ)
    (a : OriginalGraphColumnIndex h p w) : WChartRing K :=
  Polynomial.C ((PNeg K)^((u₀-2*(a.1.val : ℤ)).toNat)*Polynomial.X^a.2.val) *
    (Z K-(Y K)^2)^a.1.val

def originalCobleManuscriptGraphReconstruction (h p w : ℕ) (u₀ : ℤ) :
    (OriginalGraphColumnIndex h p w → K) →ₗ[K] WChartRing K :=
  ∑ a : OriginalGraphColumnIndex h p w,
    (LinearMap.proj a).smulRight (originalCobleManuscriptGraphColumn K h p w u₀ a)

theorem original_Coble_manuscript_graph_reconstruction_readback
    (h p w : ℕ) (u₀ : ℤ) (v : OriginalGraphColumnIndex h p w → K) :
    originalCobleManuscriptGraphReconstruction K h p w u₀ v =
      ∑ a : OriginalGraphColumnIndex h p w, v a • originalCobleManuscriptGraphColumn K h p w u₀ a := by
  simp only [originalCobleManuscriptGraphReconstruction,LinearMap.sum_apply,
    LinearMap.smulRight_apply,LinearMap.proj_apply]

theorem original_Coble_manuscript_graph_reconstructs_bounded_rows
    (h p w : ℕ) (u₀ : ℤ) (U : Fin (p+1) → K[X])
    (hDeg : ∀ j, (U j).natDegree ≤ min (6*w+38*j.val) (h+2*(p-j.val))) :
    originalCobleManuscriptGraphReconstruction K h p w u₀
      (fun a => (U a.1).coeff a.2.val) =
      ∑ j : Fin (p+1), Polynomial.C ((PNeg K)^((u₀-2*(j.val : ℤ)).toNat)*U j) *
        (Z K-(Y K)^2)^j.val := by
  rw [original_Coble_manuscript_graph_reconstruction_readback,Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro j _
  have hU : U j = ∑ k : Fin (originalGraphColumnCount h p w j),
      Polynomial.C ((U j).coeff k.val)*Polynomial.X^k.val := by
    exact ((U j).as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le (hDeg j))).trans
      (Fin.sum_univ_eq_sum_range (fun k : ℕ => Polynomial.C ((U j).coeff k)*Polynomial.X^k)
        (originalGraphColumnCount h p w j)).symm
  let P := (PNeg K)^((u₀-2*(j.val : ℤ)).toNat)
  let Zj := (Z K-(Y K)^2)^j.val
  symm
  calc
    Polynomial.C (P*U j)*Zj =
      Polynomial.C (P*(∑ k : Fin (originalGraphColumnCount h p w j),
        Polynomial.C ((U j).coeff k.val)*Polynomial.X^k.val))*Zj :=
      congrArg (fun f => Polynomial.C (P*f)*Zj) hU
    _ = ∑ k : Fin (originalGraphColumnCount h p w j),
        (U j).coeff k.val • originalCobleManuscriptGraphColumn K h p w u₀ ⟨j,k⟩ := by
      rw [Finset.mul_sum,map_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      change Polynomial.C (P*(Polynomial.C ((U j).coeff k.val)*Polynomial.X^k.val))*Zj =
        (U j).coeff k.val • (Polynomial.C (P*Polynomial.X^k.val)*Zj)
      rw [Algebra.smul_def]
      change Polynomial.C (P*(Polynomial.C ((U j).coeff k.val)*Polynomial.X^k.val))*Zj =
        Polynomial.C (Polynomial.C ((U j).coeff k.val))*(Polynomial.C (P*Polynomial.X^k.val)*Zj)
      simp only [map_mul]
      ring

theorem original_Coble_opposite_weighted_space_has_actual_manuscript_columns
    (h p w : ℕ) (u₀ : ℤ) (hNum : (h : ℤ)+2*(p : ℤ)-20*u₀=6*(w : ℤ))
    (G : WChartRing K)
    (hG : G ∈ weightedPolynomialSubspace K (fun i : ActualE0BranchIndex =>
      -originalCobleEulerAllBranchParameter K i) h p u₀.toNat) :
    ∃ v : OriginalGraphColumnIndex h p w → K,
      originalCobleManuscriptGraphReconstruction K h p w u₀ v = G := by
  obtain ⟨hP,hCoe⟩ := (mem_coefficientBox_iff_degree_bounds K h p G).mp hG.1
  obtain ⟨U,_,hDeg,hSum⟩ := original_Coble_signed_opposite_graph_rows_factor_and_degree
    K h p w u₀ hNum G hP hCoe hG.2
  exact ⟨fun a => (U a.1).coeff a.2.val,
    (original_Coble_manuscript_graph_reconstructs_bounded_rows K h p w u₀ U hDeg).trans hSum.symm⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
