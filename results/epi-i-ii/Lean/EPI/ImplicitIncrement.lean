import EPI.ImplicitThick

/-! Correct one chosen equation to the next order. All other equations keep their previous residuals to that order. -/
namespace EPI.Incidence.Implicit
noncomputable section
set_option autoImplicit false

variable {ι κ : Type*} {K : Type*} [Field K] {A B : Type*} [CommRing A] [CommRing B]

variable {ρ : A →+* K} {s : K →+* A} {w : A} {I : Ideal A}
variable {x y a b : A} {u v : D K}

variable {F : κ → Expression ι} {z z' : ι → A} {u₀ t : ι → K} {c : κ → A}

theorem thick_eval (p : ∀ z, ρ (s z) = z)
    {u : ι → D K} (h : ∀ i, Step ρ s I w (z i) (z' i) (u i)) (P : Expression ι) :
    Step ρ s I w (atValue 0 z P) (atValue 0 z' P) (atValue 0 u P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [number,number,number,jet_int]
    simpa only [map_intCast] using Step.const ρ s I w (a:A)
  | add a b v l =>
    simp only [map_add]
    exact v.add l
  | mul_X a i l =>
    rw [map_mul,map_mul,map_mul]
    apply Step.mul p l
    cases i with
    | none =>
      rw [param,param,param]
      simpa only [map_zero,jet_zero] using Step.const ρ s I w 0
    | some i => simpa using h i

def perturb (s : K →+* A) (z : ι → A) (t : ι → K) (w : A) (i : ι) :=
  z i + s (t i) * w

theorem perturb_rule (p : ∀ y, ρ (s y) = y) (h : I ≤ RingHom.ker ρ) (b : w ∈ I)
    (k : ρ ∘ z = u₀) (F : κ → Expression ι) (t : ι → K) (i : κ) :
    run F 0 (perturb s z t w) i - run F 0 z i - s (differential F u₀ t i)*w ∈
      RingHom.ker ρ * I := by
  subst u₀
  have l (i) : Step ρ s I w (z i) (perturb s z t w i) (vary (ρ ∘ z) t i) :=
    Step.adjust h b s _ _
  exact (thick_eval p l (F i)).error

theorem perturb_mem (s : K →+* A) (b : w ∈ I) (z : ι → A) (t : ι → K) (i : ι) :
    perturb s z t w i - z i ∈ I := by
  rw [perturb,add_sub_cancel_left]
  exact Ideal.mul_mem_left _ _ b

end
end EPI.Incidence.Implicit
