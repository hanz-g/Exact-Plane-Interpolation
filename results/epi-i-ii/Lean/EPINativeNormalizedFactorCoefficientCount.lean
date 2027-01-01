import EPINativeProjectiveCoefficientRecovery
import EPINativeCoefficientFieldGeneratorBound
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Data.Fin.SuccPred

/-! Count the actual independent rate parameters by coefficients
of the actual absolute factors in the complete originalized
scalar polynomial basis. Each nonzero factor is normalized by
one of its actual nonzero basis coefficients; therefore only
m coefficients per factor are needed when the basis has m+1
vectors. The associated product's nonzero common scalar is
eliminated by the distinguished generic coefficient equal to
one. This is the literal projective coefficient count. -/
namespace EPI.NativeNormalizedFactorCoefficientCount
open MvPolynomial Finset
open scoped BigOperators
set_option autoImplicit false
noncomputable section
universe u
private abbrev B (k : Type u) [Field k] := MvPolynomial (Fin 2) k

theorem actual_native_normalized_factor_coefficient_count
    {k E : Type u} [Field k] [Field E] [Algebra k E] {n m r : ℕ}
    (p : Fin (n+1) → B k) (hp : LinearIndependent k p)
    (t : Fin n → E) (ht : AlgebraicIndependent k t)
    (c : Fin (m+1) → B k)
    (q : Fin r → B E) (hq : ∀ j, q j ≠ 0)
    (a : Fin r → Fin (m+1) → E)
    (ha : ∀ j, q j = ∑ i, a j i • MvPolynomial.map (algebraMap k E) (c i))
    (hProd : Associated
      (MvPolynomial.map (algebraMap k E) (p 0) + ∑ i : Fin n,
        MvPolynomial.C (t i) * MvPolynomial.map (algebraMap k E) (p i.succ))
      (∏ j : Fin r, q j)) :
    n ≤ r * m := by
  classical
  have hNZ (j : Fin r) : ∃ i : Fin (m+1), a j i ≠ 0 := by
    by_contra h
    have hz (i : Fin (m+1)) : a j i = 0 := not_ne_iff.mp
      (fun hi => h ⟨i,hi⟩)
    exact hq j (by rw [ha j]; simp only [hz,zero_smul,Finset.sum_const_zero])
  choose i₀ hi₀ using hNZ
  let α (j : Fin r) := a j (i₀ j)
  let d : (Fin r × Fin m) → E := fun s => a s.1 ((i₀ s.1).succAbove s.2) / α s.1
  let H := IntermediateField.adjoin k (Set.range d)
  have hMem (j : Fin r) (i : Fin (m+1)) : a j i / α j ∈ H := by
    by_cases hi : i = i₀ j
    · subst i
      change α j / α j ∈ H
      rw [div_self (hi₀ j)]
      exact H.one_mem
    · obtain ⟨i',he⟩ := Fin.exists_succAbove_eq hi
      have h : d (j,i') ∈ H :=
        IntermediateField.subset_adjoin k (Set.range d) (Set.mem_range_self (j,i'))
      change a j ((i₀ j).succAbove i') / α j ∈ H at h
      rwa [he] at h
  let aH (j : Fin r) (i : Fin (m+1)) : H := ⟨a j i / α j,hMem j i⟩
  let qH (j : Fin r) : B H :=
    ∑ i, aH j i • MvPolynomial.map (algebraMap k H) (c i)
  have hComp : H.val.toRingHom.comp (algebraMap k H) = algebraMap k E := by
    apply RingHom.ext
    intro x
    exact H.val.commutes x
  have hNorm (j : Fin r) :
      MvPolynomial.map H.val.toRingHom (qH j) = (α j)⁻¹ • q j := by
    calc
      _ = ∑ i, (a j i / α j) • MvPolynomial.map (algebraMap k E) (c i) := by
        change MvPolynomial.map H.val.toRingHom
          (∑ i, aH j i • MvPolynomial.map (algebraMap k H) (c i)) = _
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro i _
        simp only [MvPolynomial.smul_eq_C_mul,map_mul,MvPolynomial.map_C,
          MvPolynomial.map_map,hComp]
        rfl
      _ = _ := by
        rw [ha j,Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [smul_smul,div_eq_mul_inv,mul_comm (a j i)]
  let Q : B H := ∏ j, qH j
  let l : E := ∏ j, (α j)⁻¹
  have hQ : MvPolynomial.map H.val.toRingHom Q = l • ∏ j, q j := by
    change MvPolynomial.map H.val.toRingHom (∏ j, qH j) = _
    rw [map_prod]
    simp_rw [hNorm,MvPolynomial.smul_eq_C_mul]
    rw [Finset.prod_mul_distrib,← map_prod]
  let G := MvPolynomial.map (algebraMap k E) (p 0) + ∑ i : Fin n,
    MvPolynomial.C (t i) * MvPolynomial.map (algebraMap k E) (p i.succ)
  obtain ⟨u,hu⟩ := hProd
  obtain ⟨s,hs,hU⟩ := isUnit_iff_eq_C_of_isReduced.mp (u.isUnit : IsUnit (u : B E))
  have hGProd : G * MvPolynomial.C s = ∏ j, q j :=
    (congrArg (G * ·) hU).symm.trans hu
  let scale := l * s
  have hl : l ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun j _ => inv_ne_zero (hi₀ j))
  have hScale : scale ≠ 0 := mul_ne_zero hl hs.ne_zero
  let rate : Fin (n+1) → E := Fin.cases 1 t
  have hG : G = ∑ i : Fin (n+1), rate i • MvPolynomial.map (algebraMap k E) (p i) := by
    simp only [G,Fin.sum_univ_succ,rate,Fin.cases_zero,Fin.cases_succ,
      MvPolynomial.smul_eq_C_mul,map_one,one_mul]
  have hQG : MvPolynomial.map H.val.toRingHom Q =
      scale • ∑ i, rate i • MvPolynomial.map (algebraMap k E) (p i) := by
    calc
      _ = l • ∏ j, q j := hQ
      _ = l • (G * MvPolynomial.C s) := congrArg (l • ·) hGProd.symm
      _ = scale • G := by
        simp only [MvPolynomial.smul_eq_C_mul,scale,map_mul]
        ring
      _ = _ := congrArg (scale • ·) hG
  obtain ⟨_,hRates⟩ :=
    NativeProjectiveCoefficientRecovery.actual_native_projective_coefficient_recovery
      p hp rate 0 rfl scale hScale H Q hQG
  have hT (i : Fin n) : t i ∈ H := hRates i.succ
  have hCount := NativeCoefficientFieldGeneratorBound.actual_native_independent_coefficients_le_generator_count
    t ht d hT
  simpa only [Fintype.card_prod,Fintype.card_fin] using hCount

end
end EPI.NativeNormalizedFactorCoefficientCount
