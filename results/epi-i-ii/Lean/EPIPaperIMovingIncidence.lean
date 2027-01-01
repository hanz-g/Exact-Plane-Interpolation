import BiranIIPath
import EPIPaperIPencilZeros

/-! An incidence system for the moving quotient. The prescribed subspace enters once, with weight k+1. There is no choice of a complement. -/
namespace EPI.MovingZero
noncomputable section
set_option autoImplicit false
open Filter Module LinearMap
variable {K : Type*} [Field K] {X : Type*}
  {V : Type*} [AddCommGroup V] [Module K V]
  {W : Type*} [AddCommGroup W] [Module K W]


open BiranII
variable {H : Type*} [AddCommGroup H] [Module K H]
  {J : Type*} [AddCommGroup J] [Module K J] {k e a : ℕ}

structure Motion (K W H J : Type*) [Field K] [AddCommGroup W] [Module K W]
    [AddCommGroup H] [Module K H] [AddCommGroup J] [Module K J] (k : ℕ) where
  proj : K → W →ₗ[K] H
  jet : Fin k → H →ₗ[K] K
  low : H →ₗ[K] J
  head : K → W →ₗ[K] (Fin k → K)
  tail : K → W →ₗ[K] J
  curve : ∀ w, polyPath (fun t => proj t w)
  first : ∀ w, polyPath (fun t => head t w)
  last : ∀ w, polyPath (fun t => tail t w)
  mid_eq : ∀ t w i, jet i (proj t w) = t^(i.val+1) * head t w i
  low_eq : ∀ t w, low (proj t w) = t^(k+1) • tail t w

namespace Motion
variable (F : Motion K W H J k) (p : V →ₗ[K] H)

def mid (t : K) : H →ₗ[K] (Fin k → K) :=
  LinearMap.pi fun i => t^(k-i.val) • F.jet i

theorem mid_zero (h : H) : F.mid 0 h = 0 := by
  funext i
  change (0:K)^(k-i.val) • F.jet i h = 0
  rw [zero_pow (by omega : k-i.val ≠ 0),zero_smul]

def system (t : K) : (W × V) →ₗ[K] H × (Fin k → K) × J :=
  ((F.proj t).coprod (t^(k+1) • p)).prod
    (((F.head t).coprod ((F.mid t).comp p)).prod ((F.tail t).coprod (F.low.comp p)))

theorem apply_system (t : K) (w : W) (v : V) :
    F.system p t (w,v) =
      (F.proj t w + t^(k+1) • p v, F.head t w + F.mid t (p v), F.tail t w + F.low (p v)) := by
  simp [system]

theorem path (x : W × V) : polyPath (fun t => F.system p t x) := by
  rcases x with ⟨w,v⟩
  simp only [apply_system]
  have h : polyPath (fun t => F.mid t (p v)) := by
    apply path_pi
    intro i
    exact path_scale (path_const (F.jet i (p v))) _
  exact path_prod (path_add (F.curve w) (path_scale (path_const (p v)) _))
    (path_prod (path_add (F.first w) h) (path_add (F.last w) (path_const _)))

end Motion

end
end EPI.MovingZero
