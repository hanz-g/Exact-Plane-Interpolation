import EPI.CobleRatio

/-! A simultaneous matching map after imposing all interpolation zeros. Separate the linear algebra from the quotient-ring calculations. -/
namespace EPI.Incidence.Coble
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked
open Module
variable {K T : Type*} [Field K] [CommRing T] [Algebra K T] {n : ℕ}
  {U V Y : Submodule K T} {E : Fin n → T →ₐ[K] K}

variable {M : Type*} [AddCommGroup M] [Module K M] [Module.Finite K V]

theorem Onto.small_kernel (e : Onto E V) (L : M →ₗ[K] T) (s : ∀ x, L x ∈ V)
    (m : ∀ x i, E i (L x) = 0) (t : finrank K V < n + finrank K M) :
    ∃ x, x ≠ 0 ∧ L x = 0 := by
  let G := L.codRestrict V s
  by_contra! z
  have j : Function.Injective G := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro x u
    by_contra a
    have q : L x = 0 := congrArg Subtype.val u
    exact z x a q
  have l : LinearMap.range G ≤ LinearMap.ker (values E V) := by
    rintro _ ⟨x,rfl⟩
    rw [LinearMap.mem_ker]
    funext i
    exact m x i
  have b := Submodule.finrank_mono l
  rw [LinearMap.finrank_range_of_inj j] at b
  have d := e.dimension
  omega

theorem norm_eq [IsDomain T] {j q w x y : T} (n : q ≠ 0) (h : j*q^2 = w^2)
    (t : q*x - w*y = 0) : x^2 - j*y^2 = 0 := by
  apply mul_left_cancel₀ (pow_ne_zero 2 n)
  rw [mul_zero,mul_sub,← mul_pow,sub_eq_zero.mp t,mul_pow,← h]
  ring

end
end EPI.Incidence.Coble
