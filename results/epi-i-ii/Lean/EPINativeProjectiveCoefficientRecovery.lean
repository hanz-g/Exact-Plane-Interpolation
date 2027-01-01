import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.FieldTheory.IntermediateField.Basic

/-! A projective polynomial coefficient vector can be recovered from
a nonzero common scalar multiple over an intermediate field. This
is the precise coefficient recovery used for the product of normalized
absolute factors of a generic moving member: the original independent
polynomial family is retained and the common scalar is eliminated by
the distinguished coefficient equal to one. -/
namespace EPI.NativeProjectiveCoefficientRecovery
open MvPolynomial Module
open scoped BigOperators
set_option autoImplicit false
noncomputable section
universe u v w z
variable {k : Type u} [Field k] {σ : Type v}

def scalarPolynomialRead (S : Type w) [Field S] [Algebra k S]
    (φ : MvPolynomial σ k →ₗ[k] k) : MvPolynomial σ S →ₗ[S] S :=
  (MvPolynomial.basisMonomials σ S).constr S
    (fun a => algebraMap k S (φ (monomial a 1)))

theorem scalarPolynomialRead_monomial
    (S : Type w) [Field S] [Algebra k S]
    (φ : MvPolynomial σ k →ₗ[k] k) (a : σ →₀ ℕ) (c : S) :
    scalarPolynomialRead S φ (monomial a c) =
      c * algebraMap k S (φ (monomial a 1)) := by
  have ha : monomial a c = c • (MvPolynomial.basisMonomials σ S) a := by
    simp [MvPolynomial.smul_monomial]
  rw [ha,map_smul,scalarPolynomialRead,Basis.constr_basis,smul_eq_mul]

theorem scalarPolynomialRead_natural
    {S : Type w} [Field S] [Algebra k S]
    {E : Type z} [Field E] [Algebra k E]
    (i : S →ₐ[k] E) (φ : MvPolynomial σ k →ₗ[k] k) (p : MvPolynomial σ S) :
    scalarPolynomialRead E φ (MvPolynomial.map i.toRingHom p) =
      i (scalarPolynomialRead S φ p) := by
  induction p using MvPolynomial.induction_on' with
  | monomial a c =>
      rw [MvPolynomial.map_monomial,scalarPolynomialRead_monomial,
        scalarPolynomialRead_monomial,map_mul,i.commutes]
      rfl
  | add p q hp hq =>
      rw [map_add,map_add,hp,hq,map_add]
      exact (map_add i _ _).symm

theorem scalarPolynomialRead_self (φ : MvPolynomial σ k →ₗ[k] k) :
    scalarPolynomialRead k φ = φ := by
  apply (MvPolynomial.basisMonomials σ k).ext
  intro a
  rw [scalarPolynomialRead,Basis.constr_basis]
  simp

theorem scalarPolynomialRead_map
    (S : Type w) [Field S] [Algebra k S]
    (φ : MvPolynomial σ k →ₗ[k] k) (p : MvPolynomial σ k) :
    scalarPolynomialRead S φ (MvPolynomial.map (algebraMap k S) p) =
      algebraMap k S (φ p) := by
  have he := scalarPolynomialRead_natural (Algebra.ofId k S) φ p
  rw [scalarPolynomialRead_self] at he
  exact he

private theorem coordinate_duals {ι : Type w} [Fintype ι] [DecidableEq ι]
    (p : ι → MvPolynomial σ k) (hp : LinearIndependent k p) :
    ∃ φ : ι → (MvPolynomial σ k →ₗ[k] k),
      ∀ i j, φ i (p j) = if j = i then 1 else 0 := by
  let f := Fintype.linearCombination k p
  have hKer : LinearMap.ker f = ⊥ :=
    LinearMap.ker_eq_bot.mpr hp.fintypeLinearCombination_injective
  let φ (i : ι) : MvPolynomial σ k →ₗ[k] k :=
    (LinearMap.proj i).comp f.leftInverse
  refine ⟨φ,?_⟩
  intro i j
  have hSingle : f (Pi.single j (1 : k)) = p j := by
    rw [Fintype.linearCombination_apply_single,one_smul]
  change f.leftInverse (p j) i = _
  rw [← hSingle,LinearMap.leftInverse_apply_of_inj hKer]
  simp [Pi.single_apply,eq_comm]

/-- If a nonzero scalar times the generic combination of the given
independent original polynomial family is defined over H, and some
original coefficient is normalized to 1, then all original
coefficients lie in that same H. No choice of a new basis or
assumption that the common scalar belongs to H is needed. -/
theorem actual_native_projective_coefficient_recovery
    {ι : Type w} [Fintype ι] [DecidableEq ι]
    {E : Type z} [Field E] [Algebra k E]
    (p : ι → MvPolynomial σ k) (hp : LinearIndependent k p)
    (c : ι → E) (i₀ : ι) (hc : c i₀ = 1)
    (scale : E) (hScale : scale ≠ 0) (H : IntermediateField k E)
    (q : MvPolynomial σ H)
    (hQ : MvPolynomial.map H.val.toRingHom q =
      scale • ∑ i, c i • MvPolynomial.map (algebraMap k E) (p i)) :
    scale ∈ H ∧ ∀ i, c i ∈ H := by
  classical
  obtain ⟨φ,hφ⟩ := coordinate_duals p hp
  let ψ (i : ι) := scalarPolynomialRead E (φ i)
  have hRead (i j : ι) :
      ψ i (MvPolynomial.map (algebraMap k E) (p j)) = if j = i then 1 else 0 := by
    change scalarPolynomialRead E (φ i) _ = _
    rw [scalarPolynomialRead_map,hφ]
    by_cases h : j = i <;> simp [h]
  have hEval (i : ι) :
      ψ i (scale • ∑ j, c j • MvPolynomial.map (algebraMap k E) (p j)) = scale * c i := by
    rw [map_smul,map_sum]
    simp_rw [map_smul,hRead,smul_eq_mul]
    apply congrArg (scale * ·)
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [hji]
    · simp
  have hMem (i : ι) : scale * c i ∈ H := by
    have hNat := scalarPolynomialRead_natural H.val (φ i) q
    have hEq : H.val (scalarPolynomialRead H (φ i) q) = scale * c i :=
      hNat.symm.trans ((congrArg (ψ i) hQ).trans (hEval i))
    exact hEq ▸ (scalarPolynomialRead H (φ i) q).property
  have hScaleH : scale ∈ H := by
    have h := hMem i₀
    rwa [hc,mul_one] at h
  refine ⟨hScaleH,?_⟩
  intro i
  have hi := H.mul_mem (H.inv_mem hScaleH) (hMem i)
  rwa [inv_mul_cancel_left₀ hScale] at hi

end
end EPI.NativeProjectiveCoefficientRecovery
