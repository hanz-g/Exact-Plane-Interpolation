import EPI.AdjointSplit

/-! Chinese remainder splitting of lengths, including the residual ideal
of a polynomial and a possibly empty family of centers. -/
namespace EPI.Adjoint
open BiranII Module LinearMap EPIOneMarkedRees EPI.Leading EPI.PolynomialJet MvPolynomial
noncomputable section
set_option autoImplicit false

variable {K : Type*} [Field K] {n k m d r : ℕ} {f g u v : R K}

variable {ι : Type*} [Fintype ι] (I J : ι → Ideal (R K))

def Separated := Pairwise (Function.onFun IsCoprime I)

omit [Fintype ι] in
theorem enlarge (e : Separated I) (h : ∀ i, I i ≤ J i) : Separated J := by
  intro i j t
  obtain ⟨p,a,q,b,w⟩ := Ideal.isCoprime_iff_exists.mp (e t)
  exact Ideal.isCoprime_iff_exists.mpr ⟨p,h i a,q,h j b,w⟩

def crt (h : Separated I) :
    (R K ⧸ ⨅ i, I i) ≃ₐ[K] ((i : ι) → R K ⧸ I i) where
  toRingEquiv := Ideal.quotientInfRingEquivPiQuotient I h
  map_smul' c y := by
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective y
    rfl

variable [∀ i, Module.Finite K (R K ⧸ I i)]

theorem finite_inf (h : Separated I) : Module.Finite K (R K ⧸ ⨅ i, I i) :=
  Module.Finite.equiv (crt I h).symm.toLinearEquiv

theorem length_inf (h : Separated I) : colength (⨅ i, I i) = ∑ i, colength (I i) := by
  rw [colength,(crt I h).toLinearEquiv.finrank_eq,finrank_pi_fintype]

theorem trace_sum (h : Separated I) (f : R K) :
    colength (traceIdeal (⨅ i, I i) f) = ∑ i, colength (traceIdeal (I i) f) := by
  let U i := residualIdeal (I i) f
  have p (i) : I i ≤ U i := Ideal.le_colon
  have j : residualIdeal (⨅ i, I i) f = ⨅ i, U i := by
    ext x
    simp only [U,residual_iff,Ideal.mem_iInf]
  let _ : ∀ i, Module.Finite K (R K ⧸ U i) := fun i => cofinite (p i)
  let _ := finite_inf I h
  have a := trace_length (⨅ i, I i) f
  rw [j,length_inf U (enlarge _ _ h p),length_inf I h] at a
  have b := Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _ => trace_length (I i) f)
  rw [Finset.sum_add_distrib] at b
  exact Nat.add_right_cancel (a.trans b.symm)

end
end EPI.Adjoint
