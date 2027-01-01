import BiranIIAvoidIncidence
import BiranIICechRees
import BiranIIClearRegular

/-! The local coefficients in D(s) for an ordinary affine chart. -/
namespace BiranII
noncomputable section
variable {K B L : Type*} [Field K] [CommRing B] [Algebra K B]
  [Field L] [Algebra K L] [Algebra B L] [IsScalarTower K B L]

def regularOpen (K : Type*) [Field K] [Algebra K B] [Algebra K L] [IsScalarTower K B L]
    (s : B) : Submodule K L where
  carrier := {z | ∃ r : ℕ, ∃ b : B, z * (algebraMap B L s)^r = algebraMap B L b}
  zero_mem' := ⟨0,0,by rw [zero_mul,map_zero]⟩
  add_mem' := by
    rintro z w ⟨i,b,hb⟩ ⟨j,c,hc⟩
    refine ⟨i+j,b*s^j+c*s^i,?_⟩
    rw [map_add,map_mul,map_mul,map_pow,map_pow,← hb,← hc,pow_add]
    ring
  smul_mem' := by
    rintro a z ⟨i,b,hb⟩
    refine ⟨i,algebraMap K B a * b,?_⟩
    rw [Algebra.smul_def,mul_assoc,hb,map_mul,IsScalarTower.algebraMap_apply K B L]

def regularLeg (K : Type*) [Field K] [Algebra K B] [Algebra K L] [IsScalarTower K B L]
    (s : B) (v : L) (hv : v ≠ 0) : CoefficientChart K L :=
  ⟨regularOpen K s,v,hv⟩

theorem regular_leg_stalk (q : B →ₐ[K] K) {s : B} (hs : q s ≠ 0) {z : L}
    (h : z ∈ regularOpen K s) : stalkOrder q 0 z := by
  obtain ⟨r,b,hb⟩ := h
  exact ⟨b,s^r,by simp,by rw [map_pow];exact pow_ne_zero r hs,by rw [map_pow,hb]⟩

theorem regular_leg_full (s b : B) : algebraMap B L b ∈ regularOpen K s :=
  ⟨0,b,by rw [pow_zero,mul_one]⟩

end
end BiranII
