import EPIPaperISexticOriginalCoblePlaneCenters
import EPIPaperISexticOriginalE0MarkedHessianSpecialization
import EPIPaperISexticOriginalTaylorCoefficientReadback
import EPIPaperISexticBinaryQuadraticSplit
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Ring

/-! A genuine linear chart direction avoiding both parameter velocities
and the actual quadratic tangent cone in the complementary direction. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
universe u

private theorem rows_nonzero {K : Type u} [Field K] {a b c d : K}
    (h : a*d-c*b ≠ 0) : (a ≠ 0 ∨ b ≠ 0) ∧ (c ≠ 0 ∨ d ≠ 0) := by
  constructor
  · by_cases ha : a = 0
    · exact Or.inr (fun hb => h (by simp only [ha,hb,zero_mul,mul_zero,sub_self]))
    · exact Or.inl ha
  · by_cases hc : c = 0
    · exact Or.inr (fun hd => h (by simp only [hc,hd,zero_mul,mul_zero,sub_self]))
    · exact Or.inl hc

private theorem affine_ne_of_avoid {K : Type u} [Field K] {a b c : K}
    (h : a ≠ 0 ∨ b ≠ 0) (hc : c ≠ -a/b) : a+c*b ≠ 0 := by
  intro he
  by_cases hb : b = 0
  · have ha : a = 0 := by simpa only [hb,mul_zero,add_zero] using he
    exact h.elim (fun hn => hn ha) (fun hn => hn hb)
  · apply hc
    apply (eq_div_iff hb).2
    calc
      c*b = (a+c*b)-a := by ring
      _ = -a := by rw [he,zero_sub]

private theorem simultaneous_nonneutral_slope {K : Type u} [Field K] [CharZero K]
    (x₀ y₀ x₁ y₁ α β γ δ : K)
    (hJ : x₀*y₁-x₁*y₀ ≠ 0) (hQ : α*δ-β*γ ≠ 0) :
    ∃ c : K, x₀+c*y₀ ≠ 0 ∧ x₁+c*y₁ ≠ 0 ∧ α*(-c)+β ≠ 0 ∧ γ*(-c)+δ ≠ 0 := by
  classical
  let S : Finset K := {-x₀/y₀, -x₁/y₁, -β/(-α), -δ/(-γ)}
  have hInf : Infinite K := Infinite.of_injective (fun n : ℕ => (n : K)) Nat.cast_injective
  obtain ⟨c, hc⟩ := @Finset.exists_notMem K hInf S
  have hh : c ≠ -x₀/y₀ ∧ c ≠ -x₁/y₁ ∧ c ≠ -β/(-α) ∧ c ≠ -δ/(-γ) := by
    simpa only [S,Finset.mem_insert,Finset.mem_singleton,not_or] using hc
  obtain ⟨h₀,h₁⟩ := rows_nonzero hJ
  have hf : α*δ-γ*β ≠ 0 := by
    rw [mul_comm γ β]
    exact hQ
  obtain ⟨ha,hb⟩ := rows_nonzero hf
  have hβ : β ≠ 0 ∨ -α ≠ 0 := ha.elim (fun h => Or.inr (neg_ne_zero.mpr h)) Or.inl
  have hδ : δ ≠ 0 ∨ -γ ≠ 0 := hb.elim (fun h => Or.inr (neg_ne_zero.mpr h)) Or.inl
  have eα : α*(-c)+β = β+c*(-α) := by ring
  have eγ : γ*(-c)+δ = δ+c*(-γ) := by ring
  exact ⟨c, affine_ne_of_avoid h₀ hh.1, affine_ne_of_avoid h₁ hh.2.1,
    fun h => affine_ne_of_avoid hβ hh.2.2.1 (eα.symm.trans h),
    fun h => affine_ne_of_avoid hδ hh.2.2.2 (eγ.symm.trans h)⟩

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

theorem originalCobleMarkedBothBranchesAndTangentConeTransverse (i : ActualE0PairIndex) :
    let a := EPI.Roster.embed K (EPI.Roster.model.left i)
    let b := EPI.Roster.embed K (EPI.Roster.model.right i)
    let ha := EPI.Roster.model.left_unit (EPI.Roster.embed K) (EPI.Roster.embed_injective K) i
    let hb := EPI.Roster.model.right_unit (EPI.Roster.embed K) (EPI.Roster.embed_injective K) i
    let U := originalCobleMarkedPlaneCoordinate K i 0
    let V := originalCobleMarkedPlaneCoordinate K i 1
    ∃ c : K,
      actualAffineImageJetCoefficient K a ha 0 + c * actualAffineImageJetCoefficient K a ha 1 ≠ 0 ∧
      actualAffineImageJetCoefficient K b hb 0 + c * actualAffineImageJetCoefficient K b hb 1 ≠ 0 ∧
      literalOriginalY0Quadratic U V (-c) 1 ≠ 0 := by
  let U := originalCobleMarkedPlaneCoordinate K i 0
  let V := originalCobleMarkedPlaneCoordinate K i 1
  let A := literalOriginalY0QuadUU U V
  let B := literalOriginalY0QuadUV U V
  let C := literalOriginalY0QuadVV U V
  have hH : literalSexticActualHessianDiscriminant K U V ≠ 0 :=
    originalY0MarkedHessianDiscriminant_ne_zero K i
  have hD : B^2-4*A*C ≠ 0 :=
    fun h => hH ((literalOriginalY0Quad_discriminant_eq_actualHessian K U V).symm.trans h)
  obtain ⟨α,β,γ,δ,hA,hB,hC,h⟩ := literalBinaryQuadratic_factor_coefficients A B C hD
  obtain ⟨c,h₀,h₁,hℓ₀,hℓ₁⟩ :=
    simultaneous_nonneutral_slope _ _ _ _ α β γ δ (pair_tangent_det_nonzero K i) h
  have hFactor : literalOriginalY0Quadratic U V (-c) 1 =
      (α*(-c)+β)*(γ*(-c)+δ) := by
    unfold literalOriginalY0Quadratic
    simpa only [RingHom.id_apply,mul_one] using
      literalBinaryQuadratic_factor_readback (RingHom.id K) A B C α β γ δ hA hB hC (-c) 1
  exact ⟨c,h₀,h₁,fun hz => mul_ne_zero hℓ₀ hℓ₁ (hFactor.symm.trans hz)⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
