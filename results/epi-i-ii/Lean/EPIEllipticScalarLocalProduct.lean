import EPIPaperIAffineTransitionLaw

/-! Two simultaneous line maps on the symmetric algebra. All base rings and ramification are allowed. -/
namespace EPI.Elliptic.Scalar
open EPI.Incidence.Coble.TwoWeights
noncomputable section
set_option autoImplicit false
variable {A B : Type*} [CommRing A] [CommRing B] {n : ℕ}


def scale (t : A) (x : Fin (n+1) → A) : Fin (n+1) → A :=
  fun i => t^(n-i.val) * x i

def pair (t c : A) (x : Fin (n+1) → A) := shift 1 c (scale t x)

theorem map_pair (φ : A →+* B) (t c : A) (x : Fin (n+1) → A) (i : Fin (n+1)) :
    φ (pair t c x i) = pair (φ t) (φ c) (φ ∘ x) i := by
  simp only [pair,shift,scale,entry,map_sum,map_mul,map_pow,map_one,map_natCast,
    Function.comp_apply]

theorem pair_add (t c : A) (x y : Fin (n+1) → A) :
    pair t c (x+y) = pair t c x + pair t c y := by
  funext i
  simp only [pair,shift,scale,Pi.add_apply,mul_add,add_mul,Finset.sum_add_distrib]

theorem pair_smul (t c a : A) (x : Fin (n+1) → A) :
    pair t c (a • x) = a • pair t c x := by
  funext i
  simp only [pair,shift,scale,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => by ring)

theorem scale_shift (t c z : A) (x : Fin (n+1) → A) :
    scale t (shift c z x) = shift c (t*z) (scale t x) := by
  funext i
  rw [scale,shift,Finset.mul_sum,shift]
  apply Finset.sum_congr rfl
  intro j _
  by_cases e : j.val < i.val
  · simp [entry,Nat.choose_eq_zero_of_lt e]
  unfold scale entry
  rw [show n-i.val = n-j.val+(j.val-i.val) by omega,pow_add,mul_pow]
  ring

end
end EPI.Elliptic.Scalar
