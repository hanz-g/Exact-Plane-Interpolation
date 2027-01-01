import EPI.SexticSubstitution
import EPI.RectanglePolynomial

/-! Homogenization in the first ruling. Keeping the second variable as
the outer polynomial agrees with the coefficients of (13.2). -/
namespace EPI.Roster.Transform
open EPI.Sextic.Sample EPI.Roster.Rect Polynomial
noncomputable section
set_option autoImplicit false
variable {K S T : Type*} [Field K] [CommRing S] [CommRing T] {H Q : ℕ}

abbrev zMap (K : Type*) [Field K] : K[X] →+* Plane K := mapRingHom C

def substitute (f : K[X] →+* S) (y : S) : Plane K →+* S :=
  eval₂RingHom (eval₂RingHom (f.comp C) y) (f X)

theorem sub_C (f : K[X] →+* S) (y : S) (p : K[X]) :
    substitute f y (C p) = eval₂ (f.comp C) y p := by
  simp only [substitute,coe_eval₂RingHom,eval₂_C]

theorem sub_Y (f : K[X] →+* S) (y : S) : substitute f y (C X) = y := by
  rw [sub_C,eval₂_X]

theorem sub_Z (f : K[X] →+* S) (y : S) : substitute f y X = f X := by
  rw [substitute,coe_eval₂RingHom,eval₂_X]

theorem sub_zMap (f : K[X] →+* S) (y : S) :
    (substitute f y).comp (zMap K) = f := by
  apply Polynomial.ringHom_ext
  · intro c
    rw [RingHom.comp_apply,zMap,coe_mapRingHom,map_C,sub_C,eval₂_C,RingHom.comp_apply]
  rw [RingHom.comp_apply,zMap,coe_mapRingHom,map_X,sub_Z]

theorem sub_lift (f : K[X] →+* S) (y : S) (p : K[X]) :
    substitute f y (zMap K p) = f p := DFunLike.congr_fun (sub_zMap f y) p

def homogeneous (v : Col H Q → K) (f : K[X] →+* S) (x y : S) : S :=
  ∑ b, f (C (v b)) * x^(H-b.1.val) * y^b.1.val * f X ^ b.2.val

theorem homogeneous_one (v : Col H Q → K) (f : K[X] →+* S) (y : S) :
    homogeneous v f 1 y = substitute f y (encode v) := by
  rw [homogeneous,encode,map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [substitute,coe_eval₂RingHom,eval₂_monomial,RingHom.comp_apply,one_pow,mul_one]

theorem homogeneous_id (v : Col H Q → K) :
    homogeneous v (zMap K) 1 (C X) = encode v := by
  rw [homogeneous,encode]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [zMap,coe_mapRingHom,map_C,map_X,one_pow,mul_one,← map_pow,← map_mul,
    C_mul_X_pow_eq_monomial]

theorem homogeneous_scalar (v : Col H Q → K) (f : K[X] →+* S) (u x y : S) :
    homogeneous v f (u*x) (u*y) = u^H * homogeneous v f x y := by
  rw [homogeneous,homogeneous,Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have e : u^H = u^(H-b.1.val)*u^b.1.val := by
    rw [← pow_add,Nat.sub_add_cancel (by omega)]
  rw [mul_pow,mul_pow,e]
  ring

theorem homogeneous_map (v : Col H Q → K) (g : S →+* T) (f : K[X] →+* S) (x y : S) :
    g (homogeneous v f x y) = homogeneous v (g.comp f) (g x) (g y) := by
  simp only [homogeneous,map_sum,map_pow,map_mul,RingHom.comp_apply]

variable (a : Contact → K)

def forward (v : Col H Q → K) : Plane K :=
  homogeneous v (zMap K) (s₀ a (zMap K) 1 (C X)) (s₁ a (zMap K) 1 (C X))

def backward (v : Col H Q → K) : Plane K :=
  homogeneous v (zMap K) (r₀ a (zMap K) 1 (C X)) (r₁ a (zMap K) 1 (C X))

theorem sub_forward (v : Col H Q → K) (f : K[X] →+* S) (y : S) :
    substitute f y (forward a v) = homogeneous v f (s₀ a f 1 y) (s₁ a f 1 y) := by
  rw [forward,homogeneous_map,sub_zMap]
  simp only [s₀,s₁,map_mul,map_add,map_one,sub_lift,sub_Y]

theorem sub_backward (v : Col H Q → K) (f : K[X] →+* S) (y : S) :
    substitute f y (backward a v) = homogeneous v f (r₀ a f 1 y) (r₁ a f 1 y) := by
  rw [backward,homogeneous_map,sub_zMap]
  simp only [r₀,r₁,map_mul,map_sub,map_one,sub_lift,sub_Y]

end
end EPI.Roster.Transform
