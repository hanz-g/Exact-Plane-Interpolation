import EPI.UnshiftJets
import Mathlib.RingTheory.PowerSeries.Expand

/-! The substitution t ↦ ξtᵃ is an injective K-algebra map.
Its action on chart arcs gives precisely the previously defined scaled rows. -/
namespace EPI.Collision
open BiranII Module LinearMap
noncomputable section
set_option autoImplicit false
variable {K V Z : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup Z] [Module K Z]
  {J : ∀ j, Layer K j →ₗ[K] Z} {k j : ℕ}
namespace Scale
open PowerSeries
variable (s : Scale K) {A : Type*} [CommRing A] [Algebra K A]

def dilate : PowerSeries K →ₐ[K] PowerSeries K where
  __ := rescale s.unit
  commutes' a := by
    change rescale _ (PowerSeries.C a) = PowerSeries.C a
    ext d
    simp only [coeff_rescale,coeff_C]
    by_cases h : d = 0 <;> simp [h]

def pull : PowerSeries K →ₐ[K] PowerSeries K :=
  (expand s.rate s.positive.ne').comp s.dilate

theorem pull_coeff (f : PowerSeries K) (d : ℕ) :
    coeff d (s.pull f) = if s.rate ∣ d then s.unit^(d/s.rate) * coeff (d/s.rate) f else 0 := by
  change coeff d (expand s.rate s.positive.ne' (rescale s.unit f)) = _
  rw [coeff_expand,coeff_rescale]

theorem pull_injective : Function.Injective s.pull := by
  intro f g e
  apply rescale_injective s.nonzero
  ext d
  have a := congrArg (coeff (s.rate*d)) e
  simp only [pull,AlgHom.comp_apply,coeff_expand_mul] at a
  exact a

variable [CharZero K] (T : Frame K A) (u : A →ₐ[K] K)

def move (p : K × K) := s.pull.comp (chartMove T u p)

theorem move_injective : Function.Injective (s.move T u) := by
  intro p q h
  apply chart_move_injective T u
  ext a : 1
  exact s.pull_injective (DFunLike.congr_fun h a)

theorem move_zero (p : K × K) (a : A) :
    coeff 0 (s.move T u p a) = u a := by
  simp [move,pull_coeff,chartMove,exp_coeff]

end Scale

end
end EPI.Collision
