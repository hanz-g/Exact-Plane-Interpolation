import EPI.ConicStarRegular

/-! The cubic identity identifies the singular direction with the
product of the three fixed edges. This verifies all hypotheses of the
monomial recursion for the star. -/
namespace EPI.Quartet.Conic
open EPIOneMarkedRees EPI.PolynomialJet EPI.PlaneLine BiranII
open MvPolynomial Module
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {a b c d : K × K} {m : ℕ} {f g : R K} {p q u v : R K}
open EPI.Leading


open Filter EPI.Polar EPI.Matching
variable {r : K}

namespace Star
variable (p x y z t : K)

def line (p x : K) : R K := X 1 - C x*axis p
def cubic := line p x * (line p y * line p z)

theorem identity :
    axis p^2*corrections p x y z 0 0 + M p x y z 0*(X 1)^3 -
      (axis p*X 1*corrections p x y z 1 0+L p x y z 0*(axis p*X 1^2)) =
      cubic p x y z * axis p := by
  simp only [corrections,M,L,initialForm,cubic,line,s₁,s₂,s₃,map_add,map_sub,map_mul,
    map_one,map_zero,map_pow]
  ring

def seed : Seed K 1 where
  a := fun _ => origin p
  b := point p x y z
  c := point p y z x
  d := point p z x y
  X := axis p
  Y := X 1
  L := L p x y z
  M := M p x y z
  unit := fun _ => 1
  phi := cubic p x y z
  base := corrections p x y z
  left := L_regular _ _ _ _
  right := M_regular _ _ _ _
  regular := regular_const _
  nonzero := one_ne_zero
  first := Eventually.of_forall (first p x y z)
  second := Eventually.of_forall fun t => by
    rw [mul_one]
    exact second p x y z t
  at_base j hj := by
    have nt : ∀ᶠ t : K in cofinite, t ≠ 0 := (Set.finite_singleton 0).compl_mem_cofinite
    exact ⟨corrections_regular p x y z j,nt.mono fun r hr => base_lift p x y z r hr j hj⟩
  initial := by
    rw [pow_one]
    exact identity p x y z

end Star

end
end EPI.Quartet.Conic
