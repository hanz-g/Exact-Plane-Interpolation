import EPI.AdjointUpper

/-! A local-to-global adjoint theorem. A failure of the dimension equality
gives a dual obstruction, whose minimal equation contradicts the two bounds. -/
namespace EPI.Adjoint
open BiranII Module LinearMap EPIOneMarkedRees EPI.Leading EPI.PolynomialJet MvPolynomial
noncomputable section
set_option autoImplicit false

variable {K : Type*} [Field K] {n k m d r : ℕ} {f g u v : R K}

variable {ι : Type*} {x y : K × K} {A B : Ideal (R K)} {c e : ℕ}

variable [Fintype ι] (p : ι → K × K) (I : ι → Ideal (R K))

theorem high [Infinite K] {σ : ℕ} (hp : Function.Injective p)
    (h : ∀ i, AtPoint (p i) (I i)) (b : σ < (d+3)^2)
    (a : ∀ f : R K, f ≠ 0 → TestsOn p I σ f) :
    finrank K (sections (⨅ i, I i) (d+1)) + (∑ i, colength (I i)) = tri (d+1) := by
  let _ : ∀ i, Module.Finite K (R K ⧸ I i) := fun i => (h i).finite
  let _ := finite_all p I hp h
  rw [← length_inf I (separate_ideals p I hp h),add_comm,← piece_dim (⨅ i, I i) (d+1)]
  congr 1
  apply le_antisymm _ (Submodule.finrank_le _)
  by_contra! t
  obtain ⟨φ,y,z,w⟩ := obstruction _ t
  let _ : Module.Finite K (AlgebraOf φ) := cofinite w
  obtain ⟨u,v,r⟩ := has_curve (⨅ i, I i)
  obtain ⟨f,m⟩ := minimal_exists φ ⟨u,w v,r⟩
  obtain ⟨C,E,x,j,l⟩ := a f m.2.1
  have e := upper p I hp φ w m.1 C E l
  obtain ⟨q,s,o⟩ := bounds φ y z m ((quarter e x).trans_lt b)
  exact incompatible q s b o e x j

end
end EPI.Adjoint
