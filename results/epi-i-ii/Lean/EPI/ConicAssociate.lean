import EPI.ConicDivisor

/-! For every level, the actual moving product is a nonzero scalar
multiple of the same fixed affine polynomial. -/
namespace EPI.Quartet.Conic
open EPIOneMarkedRees EPI.PolynomialJet EPI.PlaneLine BiranII
open MvPolynomial Module
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {a b c d : K × K} {m : ℕ} {f g : R K} {p q u v : R K}
open EPI.Leading


open Filter EPI.Polar EPI.Matching
variable {r : K}

variable {x y z : K}

variable {s : K} {j : ℕ}

variable {v : Diagram}

variable {o : Cluster K} {e : ℕ}

def affine (v : Diagram) (a b c d : K × K) (j : ℕ) :=
  pack v j (eqn a b) (eqn a c) (v.edge a b c d)

theorem affine_prod (v : Diagram) (a b c d : K × K) (j : ℕ) (f : R K) :
    affine v a b c d j*f =
      eqn a b^(v.p-j)*(eqn a c^(v.q-j)*(v.edge a b c d^(v.r-j)*f)) := by
  rw [affine,pack,mul_assoc,mul_assoc]

namespace Model
variable (w : Model o s)

theorem association (j : ℕ) : ∀ᶠ t in cofinite, ∃ u : K, u ≠ 0 ∧
    affine o.v (w.seed.a t) (w.seed.b t) (w.seed.c t) (w.seed.d t) j =
      C u*w.divisor j := by
  filter_upwards [w.along,w.ab.intercept_eq,w.ac.intercept_eq,w.third.intercept_eq]
    with t k a b c
  let v := weightAt o.v s (w.seed.a t) (w.seed.b t) (w.seed.c t) (w.seed.d t) j
  refine ⟨v/(w.scale j),div_ne_zero (k.weight_ne j) (w.scale_ne _),?_⟩
  rw [divisor,← mul_assoc,← map_mul,div_mul_cancel₀ _ (w.scale_ne _),
    affine,k.first.eqn,k.second.eqn,k.third_eq,a,b,c]
  simp only [v,weightAt,pinned,pack,map_mul,map_pow,mul_pow]
  ring

theorem association_iff (j : ℕ) : ∀ᶠ t in cofinite,
    ∀ f : R K, (w.divisor j * f ∈ system o.v.w (w.motion t).points (o.v.l+j)) ↔
      affine o.v (w.seed.a t) (w.seed.b t) (w.seed.c t) (w.seed.d t) j * f ∈
        system o.v.w (w.motion t).points (o.v.l+j) := by
  filter_upwards [w.association j] with t a
  obtain ⟨u,hu,e⟩ := a
  intro f
  rw [e,mul_assoc,← smul_eq_C_mul]
  exact (Submodule.smul_mem_iff _ hu).symm

end Model

end
end EPI.Quartet.Conic
