import EPI.SexticParity

/-! Change of homogeneous coordinates in I (13.5). The signs in the
adjugate are fixed by the old and opposite contact graphs. -/
namespace EPI.Roster.Transform
open EPI.Sextic.Sample EPI.Roster.Rect Polynomial
noncomputable section
set_option autoImplicit false
variable {K S : Type*} [Field K] [CommRing S]
variable (a : Contact → K) (f : K[X] →+* S)

def s₀ (x y : S) := f (evenPart a) * x + f (oddPart a) * y
def s₁ (x y : S) := f X * f (oddPart a) * x + f (evenPart a) * y
def r₀ (x y : S) := f (evenPart a) * x - f (oddPart a) * y
def r₁ (x y : S) := f (evenPart a) * y - f X * f (oddPart a) * x

theorem norm_at :
    f (evenPart a)^2 - f X * f (oddPart a)^2 = f (delta a)^2 := by
  simpa only [map_sub,map_mul,map_pow] using congrArg f (determinant a)

theorem forward_backward (x y : S) :
    s₀ a f (r₀ a f x y) (r₁ a f x y) = f (delta a)^2 * x ∧
    s₁ a f (r₀ a f x y) (r₁ a f x y) = f (delta a)^2 * y := by
  rw [← norm_at]
  unfold r₀ r₁ s₀ s₁
  constructor <;> ring

theorem backward_forward (x y : S) :
    r₀ a f (s₀ a f x y) (s₁ a f x y) = f (delta a)^2 * x ∧
    r₁ a f (s₀ a f x y) (s₁ a f x y) = f (delta a)^2 * y := by
  rw [← norm_at]
  unfold r₀ r₁ s₀ s₁
  constructor <;> ring

theorem forward_graph (x y : S) :
    f X * s₀ a f x y ^ 2 - s₁ a f x y ^ 2 = f (delta a)^2 * (f X*x^2 - y^2) := by
  rw [← norm_at]
  unfold s₀ s₁
  ring

theorem backward_graph (x y : S) :
    f X * r₀ a f x y ^ 2 - r₁ a f x y ^ 2 = f (delta a)^2 * (f X*x^2 - y^2) := by
  rw [← norm_at]
  unfold r₀ r₁
  ring

theorem on_graph (y : K) :
    s₀ a (evalRingHom (y^2)) 1 y = (product a).eval y ^ 2 ∧
    s₁ a (evalRingHom (y^2)) 1 y = y * (product a).eval y ^ 2 ∧
    r₀ a (evalRingHom (y^2)) 1 y = (product a).eval (-y) ^ 2 ∧
    r₁ a (evalRingHom (y^2)) 1 y = y * (product a).eval (-y) ^ 2 := by
  have e := congrArg (eval y) (split_sq a)
  have g := congrArg (eval (-y)) (split_sq a)
  simp only [eval_pow,eval_add,eval_comp,eval_mul,eval_X,neg_sq] at e g
  rw [e,g]
  simp only [s₀,s₁,r₀,r₁,coe_evalRingHom,eval_X]
  constructor
  · ring
  refine ⟨by ring,by ring,by ring⟩

theorem norm_graph (y : K) :
    (delta a).eval (y^2) = (product a).eval y * (product a).eval (-y) := by
  simpa only [eval_comp,eval_pow,eval_X,eval_mul,reflected,eval_neg]
    using congrArg (eval y) (norm_sq a)

theorem at_branch (e : Contact) : (product a).eval (a e) = 0 := by
  rw [product,eval_prod]
  apply Finset.prod_eq_zero (Finset.mem_univ e)
  rw [eval_sub,eval_X,eval_C,sub_self]

theorem at_square (e : Contact) : (delta a).eval (a e ^ 2) = 0 := by
  rw [norm_graph,at_branch,zero_mul]

end
end EPI.Roster.Transform
