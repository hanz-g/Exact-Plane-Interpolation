import EPI.ContactQuotient

/-! A linear injection from any subspace passing the finite tests
to the actual ruled coefficient space. The map has a verified formula. -/
namespace EPI.Roster.Direct
open EPI.Sextic.Sample EPI.Roster.Rect EPI.Roster.Transform Polynomial
noncomputable section
set_option autoImplicit false
open Module
variable {d m t w h : ℕ}
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

def multiply (c : K) (h q t w m : ℕ) :
    target c h q t w →ₗ[K] Plane K where
  toFun z := C (product (param c)^m) * encode z.val
  map_add' z y := by
    change _ * (encodeLinear K h q (z.val + y.val)) = _
    rw [map_add,mul_add]
    rfl
  map_smul' x z := by
    change _ * (encodeLinear K h q (x • z.val)) = _
    rw [map_smul,mul_smul_comm,RingHom.id_apply]
    rfl

theorem multiply_inj (c : K) (h q t w m : ℕ) : Function.Injective (multiply c h q t w m) := by
  intro x y e
  exact Subtype.ext (encode_injective
    (mul_left_cancel₀ (C_ne_zero.mpr (pow_ne_zero m (product_nonzero (param c)))) e))

variable {c : K} {S : Submodule K (BasisIndex d → K)}

def descend (hS : ∀ v ∈ S, Good c m v) (hw : d = 6*(d/6)+w) (ht : m+t = 2*(d/6))
    (hh : 6*d+2*(d/6) = 20*m+h) : S →ₗ[K] target c h (d/6) t w :=
  pullLinear ((numerator c d).comp S.subtype) (multiply c h (d/6) t w m)
    (multiply_inj ..) (fun v => into_target (hS _ v.property) hw ht hh)

theorem descend_formula (hS : ∀ v ∈ S, Good c m v) (hw : d = 6*(d/6)+w) (ht : m+t = 2*(d/6))
    (hh : 6*d+2*(d/6) = 20*m+h) (v : S) :
    numerator c d v.val = C (product (param c)^m) * encode (descend hS hw ht hh v).val :=
  (into_target (hS _ v.property) hw ht hh).choose_spec

theorem descend_inj (hS : ∀ v ∈ S, Good c m v) (hw : d = 6*(d/6)+w) (ht : m+t = 2*(d/6))
    (hh : 6*d+2*(d/6) = 20*m+h) : Function.Injective (descend hS hw ht hh) := by
  intro v u e
  apply Subtype.ext
  apply num_inj c d
  rw [descend_formula hS hw ht hh v,descend_formula hS hw ht hh u,e]

theorem good_bound (hS : ∀ v ∈ S, Good c m v) (hw : d = 6*(d/6)+w) (ht : m+t = 2*(d/6))
    (hh : 6*d+2*(d/6) = 20*m+h) :
    finrank K S ≤ finrank K (target c h (d/6) t w) :=
  LinearMap.finrank_le_finrank_of_injective (descend_inj hS hw ht hh)

end
end EPI.Roster.Direct
