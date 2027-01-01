import EPI.LeadingComparison

/-! The source of (13.5), defined directly by the conditions (13.4)
on polynomials of bidegree (H,Q). -/
namespace EPI.Roster.Transform
open EPI.Sextic.Sample EPI.Roster.Rect Polynomial
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {H Q P t W : ℕ}

theorem plane_smul (c : K) (p : Plane K) : c • p = C (C c) * p := by
  ext i j
  rw [AddMonoidAlgebra.coeff_smul_apply,coeff_C_mul,smul_eq_C_mul]

theorem arc_smul (b c : K) (p : Plane K) : arc b (c • p) = c • arc b p := by
  rw [plane_smul,plane_smul,map_mul,arc,sub_C,eval₂_C,RingHom.comp_apply,base_C]

def observe (H Q : ℕ) (b : K) : (Col H Q → K) →ₗ[K] Plane K where
  toFun v := arc b (encodeLinear K H Q v)
  map_add' v w := by rw [map_add,map_add]
  map_smul' c v := by rw [map_smul,arc_smul,RingHom.id_apply]

variable (a Φ : Contact → K)

def compareLinear (H Q t W : ℕ) (e : Contact) : (Col H Q → K) →ₗ[K] K[X] where
  toFun v := C ((tangent a e ^ t * Φ e ^ W)⁻¹) * ((observe H Q (a e)) v).coeff t
  map_add' v w := by rw [map_add,coeff_add,mul_add]
  map_smul' c v := by rw [map_smul,AddMonoidAlgebra.coeff_smul_apply,mul_smul_comm,RingHom.id_apply]

theorem old_iff (v : Col H Q → K) (t : ℕ) :
    OldOrder a v t ↔ ∀ e, X^t ∣ observe H Q (a e) v :=
  forall_congr' fun _ => contact_iff _ _ _

theorem compared_iff (v : Col H Q → K) (t W : ℕ) :
    Compared a Φ v t W ↔ ∀ g i, compareLinear a Φ H Q t W (g,i,false) v =
      compareLinear a Φ H Q t W (g,i,true) v := Iff.rfl

def ruled (H Q t W : ℕ) : Submodule K (Col H Q → K) where
  carrier := {v | OldOrder a v t ∧ Compared a Φ v t W}
  zero_mem' := by
    refine ⟨(old_iff _ _ _).mpr fun e => ?_,(compared_iff _ _ _ _ _).mpr fun g i => ?_⟩
    · rw [map_zero]
      exact dvd_zero _
    rw [map_zero,map_zero]
  add_mem' := by
    rintro x y ⟨hx,cx⟩ ⟨hy,cy⟩
    refine ⟨(old_iff _ _ _).mpr fun e => ?_,(compared_iff _ _ _ _ _).mpr fun g i => ?_⟩
    · rw [map_add]
      exact dvd_add ((old_iff _ _ _).mp hx e) ((old_iff _ _ _).mp hy e)
    rw [map_add,map_add,(compared_iff _ _ _ _ _).mp cx,(compared_iff _ _ _ _ _).mp cy]
  smul_mem' := by
    rintro c x ⟨hx,cx⟩
    refine ⟨(old_iff _ _ _).mpr fun e => ?_,(compared_iff _ _ _ _ _).mpr fun g i => ?_⟩
    · rw [map_smul,plane_smul]
      exact dvd_mul_of_dvd_right ((old_iff _ _ _).mp hx e) _
    rw [map_smul,map_smul,(compared_iff _ _ _ _ _).mp cx]

theorem ruled_iff (v : Col H Q → K) :
    v ∈ ruled a Φ H Q t W ↔
      (∀ e, X^t ∣ arc (a e) (encode v)) ∧
      ∀ g i, normalized a Φ v t W (g,i,false) = normalized a Φ v t W (g,i,true) :=
  and_congr (old_iff a v t) Iff.rfl

def backwardLinear (H Q : ℕ) : (Col H Q → K) →ₗ[K] Plane K where
  toFun := backward a
  map_add' v w := by
    simp only [backward,homogeneous,Pi.add_apply,map_add,add_mul,Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [backward,homogeneous,Pi.smul_apply,smul_eq_mul,map_mul,RingHom.id_apply,
      Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [plane_smul,zMap,coe_mapRingHom,map_C]
    ring

def recorded (t U Q : ℕ) : Pieces K Q →ₗ[K] Plane K :=
  (LinearMap.mulLeft K (zMap K (delta a ^ t))).comp (assembleLinear a Q U)

theorem recorded_injective (t U Q : ℕ) : Function.Injective (recorded a t U Q) := by
  intro v w h
  apply assemble_injective a U Q
  exact mul_left_cancel₀ ((map_ne_zero_iff _ z_injective).mpr (pow_ne_zero _ (delta_ne a))) h

end
end EPI.Roster.Transform
