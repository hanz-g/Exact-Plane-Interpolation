import EPI.AdjointHalves

/-! The local upper certificate at a proper point, including a retained
order zero. The same multiplicity e works for the intersection test. -/
namespace EPI.Adjoint
open BiranII Module LinearMap EPIOneMarkedRees EPI.Leading EPI.PolynomialJet MvPolynomial
noncomputable section
set_option autoImplicit false

variable {K : Type*} [Field K] {n k m d r : ℕ} {f g u v : R K}

variable {l : R K} {p : K × K}

theorem halves_length (t : Exact 0 n (shift p f)) (a b : ℕ)
    (x : a ≤ b+1) (y : b ≤ a+1) :
    colength (traceIdeal (markedIdeal p^a) f) + colength (traceIdeal (markedIdeal p^b) f)
      + (cap n (a+b))^2 = (a+b+1)*cap n (a+b) := by
  have l := ordinary_length t a
  have r := ordinary_length t b
  have z := halves a b n x y
  omega

theorem local_power (p : K × K) (m : ℕ) (h : f ≠ 0) :
    ∃ e, f ∈ markedIdeal p ^ e ∧ LocalBound p (markedIdeal p ^ m) f ((m+1)*e) (e^2) := by
  have z : shift p f ≠ 0 := fun e => h ((shift p).injective (e.trans (map_zero _).symm))
  obtain ⟨n,t⟩ := order_exists (Or.inl (rfl : (0 : R K) = 0)) z
  refine ⟨cap n m,(ordinary ..).mp (t.1.mono (min_le_left ..)),?_⟩
  let a := m/2
  let b := (m+1)/2
  have v : a+b = m := by unfold a b;omega
  refine ⟨markedIdeal p^a, markedIdeal p^b,⟨a,le_refl _⟩,⟨b,le_refl _⟩,?_,?_⟩
  · intro x i y j
    rw [← v,pow_add]
    exact Ideal.mul_mem_mul i j
  · have l := halves_length t a b (by unfold a b;omega) (by unfold a b;omega)
    rw [v] at l
    exact l.le

end
end EPI.Adjoint
