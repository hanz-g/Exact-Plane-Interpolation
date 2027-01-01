import EPI.TailLinked
import EPI.TailSurface
import EPI.TailUniform
import EPI.StripIntervals

/-! I §§3,11. A divided specialization and a transverse fast image imply the required generic bound. The existence of the specialization is left as input. -/

namespace EPI.Tail
noncomputable section
set_option autoImplicit false
open Finset

open Module LinearMap EPIShared.ActualAtSitesMatrix

def sections (d m : ℤ) : ℤ := genericDim (fun _ : Fin 10 => m.toNat) (d.toNat+1)

structure Limit (d m a b : ℤ) (z : ℚ) where
  h : Class → ℤ
  cost : Class → ℤ
  surface : Surface h cost
  K : Type
  [field : Field K]
  X : Type
  [xadd : AddCommGroup X]
  [xmodule : Module K X]
  V : Type
  [vadd : AddCommGroup V]
  [vmodule : Module K V]
  [vfinite : FiniteDimensional K V]
  S : Type
  [sadd : AddCommGroup S]
  [smodule : Module K S]
  F : Type
  [fadd : AddCommGroup F]
  [fmodule : Module K F]
  x : X →ₗ[K] V
  f : V →ₗ[K] F
  g : V →ₗ[K] S
  Bf : Submodule K F
  Bs : Submodule K S
  [finite : FiniteDimensional K Bs]
  domain : sections d m ≤ finrank K X
  injective : Function.Injective x
  fast_mem : ∀ v, f (x v) ∈ Bf
  slow_mem : ∀ v, g (x v) ∈ Bs
  fast_kernel : (finrank K (ker f):ℤ) ≤ h (Class.term d m (a+1) b)
  slow_kernel : (finrank K (ker g):ℤ) ≤ h (Class.term d m a (b+1))
  slow_dimension : (finrank K Bs:ℤ) ≤ ts d m a b - slow d m a b (floorSum b z)
  transverse : min (finrank K (range (f.domRestrict (Bs.comap g))):ℤ)
      (fast d m a (floorSum b z)) ≤
    finrank K (range (Bf.mkQ.comp (f.domRestrict (Bs.comap g))))

variable {d m a b : ℤ} {z : ℚ}

theorem Limit.comparison (r : Limit d m a b z) :
    sections d m ≤ max (r.h (Class.term d m (a+1) b))
      (r.h (Class.term d m a (b+1))+ts d m a b-δ d m a b) := by
  let := r.field
  let := r.xadd
  let := r.xmodule
  let := r.vadd
  let := r.vmodule
  let := r.vfinite
  let := r.sadd
  let := r.smodule
  let := r.fadd
  let := r.fmodule
  let := r.finite
  have u := linked_bound r.x r.f r.g r.Bf r.Bs r.injective r.fast_mem r.slow_mem
    r.slow_dimension r.transverse
  rw [split] at u
  exact r.domain.trans (u.trans (max_le_max r.fast_kernel (by have := r.slow_kernel; omega)))

theorem Limit.bound (r : Limit d m a b z) (t : Residuals d m a b) :
    sections d m ≤ H d m := by
  have i := r.surface.bound (Class.fast_frame d m a b) t.1
  have j := r.surface.bound (Class.slow_frame d m a b) t.2
  exact r.comparison.trans (max_le i (by omega))

end
end EPI.Tail
