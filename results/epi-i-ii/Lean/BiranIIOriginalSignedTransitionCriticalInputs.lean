import BiranIIOriginalSignedTransitionAdjointNorm
import BiranIIOriginalClusterOrderAtSigned
import EPI.AsymptoticBound

/-! The exact bounded input estimates for the two original critical
degrees in §11.1.  The actual modified signed order vector retains
near order -1; only its polynomial row is clipped.  There is no
assumed generic rank or substitute marked surface. -/
namespace BiranII.OriginalSignedTransitionCriticalInputs
open EPI.Quartet EPI.Quartet.Cluster EPI.Quartet.Criteria EPI.Quartet.Asymptotic
open BiranII BiranII.OriginalClusterOrderAtSigned BiranII.OriginalSignedTransitionAdjointNorm
open scoped BigOperators
set_option autoImplicit false
noncomputable section

theorem actual_original_critical_degree_radius_bound {L : Type*} [Fintype L]
    (m : L → ℕ) (k : ℕ) (h : critical (jetLength m) k) :
    let R := EPI.Quartet.Asymptotic.radius m
    let N : ℝ := Fintype.card L
    R-2 < (k : ℝ) ∧ (k : ℝ) ≤ R+N ∧
    ∀ d : ℕ, (d+1=k ∨ d=k) → |(d : ℝ)-R| ≤ N+3 := by
  classical
  intro R N
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hN : 0 ≤ N := by positivity
  have hR₂ : R^2 = (Criteria.normSq m : ℝ) := EPI.Quartet.Asymptotic.radius_sq m
  have hEach (i : L) : (m i : ℝ) ≤ R := by
    have hNat : (m i)^2 ≤ Criteria.normSq m :=
      Finset.single_le_sum (fun j (_ : j ∈ (Finset.univ : Finset L)) => Nat.zero_le ((m j)^2))
        (Finset.mem_univ i)
    have hSq : (m i : ℝ)^2 ≤ (Criteria.normSq m : ℝ) := by exact_mod_cast hNat
    rw [← hR₂] at hSq
    exact le_of_sq_le_sq hSq hR
  have hSum : (Criteria.total m : ℝ) ≤ N*R := by
    have h' := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset L)) => hEach i)
    simpa [Criteria.total,N,Nat.cast_sum,nsmul_eq_mul] using h'
  have hL : 2*(jetLength m : ℝ) = R^2+(Criteria.total m : ℝ) := by
    rw [hR₂]
    exact_mod_cast Criteria.length_identity m
  have hTri (j : ℕ) : 2*(tri j : ℝ) = (j : ℝ)*((j : ℝ)+1) := by
    exact_mod_cast tri_double j
  have hLo : (k : ℝ)*((k : ℝ)+1) ≤ 2*(jetLength m : ℝ) := by
    rw [← hTri k]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast h.1) (by norm_num)
  have hHi : 2*(jetLength m : ℝ) < ((k : ℝ)+1)*((k : ℝ)+2) := by
    have hT := hTri (k+1)
    push_cast at hT
    have hJ : (jetLength m : ℝ) < (tri (k+1) : ℝ) := by exact_mod_cast h.2
    linarith only [hT,hJ]
  have hK₀ : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
  have hLow : R-2 < (k : ℝ) := by
    have hSq : R^2 < ((k : ℝ)+2)^2 := by
      nlinarith only [hL,hHi,hK₀,(Nat.cast_nonneg (Criteria.total m) :
        0 ≤ (Criteria.total m : ℝ))]
    have hRk : R < (k : ℝ)+2 :=
      (sq_lt_sq₀ hR (by positivity)).mp hSq
    linarith only [hRk]
  have hUp : (k : ℝ) ≤ R+N := by
    have hSq : (k : ℝ)^2 ≤ (R+N)^2 := by
      nlinarith only [hL,hLo,hSum,hK₀,mul_nonneg hR hN,sq_nonneg N]
    exact le_of_sq_le_sq hSq (add_nonneg hR hN)
  refine ⟨hLow,hUp,?_⟩
  intro d hd
  rcases hd with hd | rfl
  · have hdR : (d : ℝ)+1 = (k : ℝ) := by exact_mod_cast hd
    exact abs_le.mpr ⟨by linarith only [hLow,hdR,hN],
      by linarith only [hUp,hdR]⟩
  · exact abs_le.mpr ⟨by linarith only [hLow,hN],by linarith only [hUp]⟩

variable {K I J : Type*} [Field K] [Fintype I] [Fintype J]

omit [Fintype I] [Fintype J] in
theorem actual_original_signed_modified_rounding_bound
    (n : I → ℕ) (o : J → Cluster K)
    (A B : Finset (Odd o)) (T : Finset (Even o)) (hAB : Disjoint A B)
    (R : ℝ) (hR : 0 < R) :
    let δ (j : J) : ℤ := by
      classical
      exact if lowers o B j then -1 else if raises o A T j then 1 else 0
    let nV (j : J) : ℕ := (((o j).v.l : ℤ)+δ j).toNat
    let nH (b : J × Fin 3) : ℤ :=
      (![ ((o b.1).v.p : ℤ),((o b.1).v.q : ℤ),((o b.1).v.r : ℤ)] : Fin 3 → ℤ) b.2 - δ b.1
    let a := actualSignedRetainedOrders n nV nH
    let w (j : J) : Orders :=
      ⟨nV j,(nH (j,0)).toNat,(nH (j,1)).toNat,(nH (j,2)).toNat⟩
    let x := transform (ray R (totalWeight n o))
    (∀ b, -1 ≤ nH b) ∧ w = orderAt o A B T ∧
      ∀ i, |(a i : ℝ)-R*x i| ≤ 2 := by
  classical
  intro δ nV nH a w x
  have hn (b : J × Fin 3) : -1 ≤ nH b := by
    rcases b with ⟨j,i⟩
    obtain ⟨_,_,_,hp,_,hq,_,hr,_⟩ := actual_original_orderAt_signed_clipping o A B T hAB j
    fin_cases i
    · exact hp
    · exact hq
    · exact hr
  have hW : w = orderAt o A B T := by
    funext j
    obtain ⟨_,_,hl,_,hp,_,hq,_,hr⟩ := actual_original_orderAt_signed_clipping o A B T hAB j
    have h0 : nV j = (orderAt o A B T j).l := hl
    have h1 : (nH (j,0)).toNat = (orderAt o A B T j).p := hp
    have h2 : (nH (j,1)).toNat = (orderAt o A B T j).q := hq
    have h3 : (nH (j,2)).toNat = (orderAt o A B T j).r := hr
    calc
      w j = (⟨(orderAt o A B T j).l,(orderAt o A B T j).p,
        (orderAt o A B T j).q,(orderAt o A B T j).r⟩ : Orders) := by
        change (⟨nV j,(nH (j,0)).toNat,(nH (j,1)).toNat,(nH (j,2)).toNat⟩ : Orders) = _
        rw [h0,h1,h2,h3]
      _ = orderAt o A B T j := by cases orderAt o A B T j; rfl
  refine ⟨hn,hW,?_⟩
  let base := vector n (plain o)
  have hδ (j : J) : |(δ j : ℝ)| ≤ 1 := by
    unfold δ
    split_ifs <;> norm_num
  have hV (j : J) : (nV j : ℝ) = ((o j).v.l : ℝ)+(δ j : ℝ) := by
    have hN : 0 ≤ ((o j).v.l : ℤ)+δ j :=
      (actual_original_orderAt_signed_clipping o A B T hAB j).2.1
    have hCast : (nV j : ℤ) = ((o j).v.l : ℤ)+δ j := Int.toNat_of_nonneg hN
    exact_mod_cast hCast
  have hShift (i : Labels I J) : |(a i : ℝ)-(base i : ℝ)| ≤ 1 := by
    rcases i with i|⟨j,k⟩
    · change |(n i : ℝ)-(n i : ℝ)| ≤ 1
      norm_num
    · fin_cases k
      · change |(nV j : ℝ)-((o j).v.l : ℝ)| ≤ 1
        rw [hV,add_sub_cancel_left]
        exact hδ j
      · change |((((o j).v.p : ℤ)-δ j : ℤ) : ℝ)-((o j).v.p : ℝ)| ≤ 1
        push_cast
        rw [show ((o j).v.p : ℝ)-(δ j : ℝ)-((o j).v.p : ℝ) =
          -(δ j : ℝ) from by ring,abs_neg]
        exact hδ j
      · change |((((o j).v.q : ℤ)-δ j : ℤ) : ℝ)-((o j).v.q : ℝ)| ≤ 1
        push_cast
        rw [show ((o j).v.q : ℝ)-(δ j : ℝ)-((o j).v.q : ℝ) =
          -(δ j : ℝ) from by ring,abs_neg]
        exact hδ j
      · change |((((o j).v.r : ℤ)-δ j : ℤ) : ℝ)-((o j).v.r : ℝ)| ≤ 1
        push_cast
        rw [show ((o j).v.r : ℝ)-(δ j : ℝ)-((o j).v.r : ℝ) =
          -(δ j : ℝ) from by ring,abs_neg]
        exact hδ j
  have hBase (i : Labels I J) : |(base i : ℝ)-R*x i| ≤ 1 := by
    have h := transform_error n o hR i
    change |(base i : ℝ)/R-x i| ≤ 1/R at h
    rw [show (base i : ℝ)/R-x i = ((base i : ℝ)-R*x i)/R from by
      field_simp [hR.ne'],abs_div,abs_of_pos hR,div_le_div_iff_of_pos_right hR] at h
    exact h
  intro i
  calc
    _ = |((a i : ℝ)-(base i : ℝ))+((base i : ℝ)-R*x i)| := by
      rw [show (a i : ℝ)-R*x i = ((a i : ℝ)-(base i : ℝ))+((base i : ℝ)-R*x i) from by ring]
    _ ≤ |(a i : ℝ)-(base i : ℝ)|+|(base i : ℝ)-R*x i| := abs_add_le _ _
    _ ≤ 2 := by linarith only [hShift i,hBase i]

end
end BiranII.OriginalSignedTransitionCriticalInputs
