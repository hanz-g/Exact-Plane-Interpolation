import EPI.AdjointLinear

/-! For each member of a pencil the other linear forms are injective on
its kernel unless the two generators have a simultaneous kernel. -/
namespace EPI.Adjoint
open BiranII Module LinearMap EPIOneMarkedRees EPI.Leading EPI.PolynomialJet MvPolynomial
noncomputable section
set_option autoImplicit false

variable {K : Type*} [Field K] {n k m d r : ℕ} {f g u v : R K}

variable {a b l : R K} {s t : K}

def Shared (f g a b l : R K) (n : ℕ) : Prop :=
  ∃ u, Live f g n u ∧ Killed f g n a u ∧ Killed f g n b u ∧ Killed f g n l u

theorem shared_of_two (p : Live f g n u)
    (x : Killed f g n (motion a b s) u) (y : Killed f g n (motion a b t) u)
    (k : Killed f g n l u) (j : s ≠ t) : Shared f g a b l n := by
  have z : b*u ∈ pair f g (n+1) := by
    apply ((pair f g (n+1)).smul_mem_iff (sub_ne_zero.mpr j)).mp
    rw [smul_eq_C_mul,map_sub,show (C s-C t)*(b*u)=motion a b s*u-motion a b t*u by
      unfold motion;ring]
    exact Submodule.sub_mem _ x y
  refine ⟨u,p,?_,z,k⟩
  have e := Submodule.sub_mem _ (show motion a b s * u ∈ pair f g (n+1) from x)
    (Submodule.smul_mem _ s z)
  rw [smul_eq_C_mul,motion,add_mul,mul_assoc,add_sub_cancel_right] at e
  exact e

theorem separate (p : Live f g n u) (x : Killed f g n (motion a b s) u)
    (k : Killed f g n l u) (j : s ≠ t) (q : Small a) (r : Small b) (e : ¬ Shared f g a b l n) :
    Live f g (n+1) (motion a b t * u) :=
  ⟨raise (small_motion q r t) p.1,fun y => e (shared_of_two p x y k j)⟩

end
end EPI.Adjoint
