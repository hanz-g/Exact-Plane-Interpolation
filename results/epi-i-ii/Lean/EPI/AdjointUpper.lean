import EPI.AdjointLocal

/-! Local input for the high adjoint test. Bound the obstruction by the
sum of the trace lengths over all centers. -/
namespace EPI.Adjoint
open BiranII Module LinearMap EPIOneMarkedRees EPI.Leading EPI.PolynomialJet MvPolynomial
noncomputable section
set_option autoImplicit false

variable {K : Type*} [Field K] {n k m d r : ℕ} {f g u v : R K}

variable {ι : Type*} {x y : K × K} {A B : Ideal (R K)} {c e : ℕ}

variable [Fintype ι] (p : ι → K × K) (I : ι → Ideal (R K))

def TestsOn (σ : ℕ) (f : R K) : Prop := ∃ C E : ι → ℕ,
    (∑ i, C i)^2 ≤ σ*(∑ i, E i) ∧
    (∑ i, C i)^2 ≤ σ*f.totalDegree^2 ∧
    ∀ i, LocalBound (p i) (I i) f (C i) (E i)

theorem upper (hp : Function.Injective p) (φ : R K →ₗ[K] K)
    [Module.Finite K (AlgebraOf φ)] (w : (⨅ i, I i) ≤ radical φ)
    (a : f ∈ radical φ) (C E : ι → ℕ)
    (s : ∀ i, LocalBound (p i) (I i) f (C i) (E i)) :
    colength (radical φ) + ∑ i, E i ≤ ∑ i, C i := by
  choose B D x y z t using s
  let _ : ∀ i, Module.Finite K (R K ⧸ B i) := fun i => (x i).finite
  let _ : ∀ i, Module.Finite K (R K ⧸ D i) := fun i => (y i).finite
  let _ := finite_all p B hp x
  let _ := finite_all p D hp y
  have j (u) (b : u ∈ ⨅ i, B i) (v) (d : v ∈ ⨅ i, D i) : φ (u*v) = 0 := by
    rw [Ideal.mem_iInf] at b d
    exact vanishes φ (w (Ideal.mem_iInf.mpr (fun i => z i u (b i) v (d i))))
  have l := trace_bound φ _ _ j a
  rw [trace_sum B (separate_ideals p B hp x),trace_sum D (separate_ideals p D hp y)] at l
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => t i)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib] at h
  exact (Nat.add_le_add_right l _).trans h

end
end EPI.Adjoint
