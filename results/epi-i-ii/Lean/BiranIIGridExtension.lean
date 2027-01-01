import BiranIIPlaneDescent
import BiranIIPlaneEqualizer

/-! Sections on a pair of perpendicular charts meeting the line at
infinity. Denominators may have arbitrarily many repeated factors;
the corresponding bound has the full degree of the denominator. -/
namespace BiranII
open Polynomial LinearMap
noncomputable section
variable {K ι : Type*} [Field K] [CharZero K] {L : Type*}
  [Field L] [Algebra K L] [Algebra (planeRing K) L] [IsScalarTower K (planeRing K) L]
  [IsFractionRing (planeRing K) L]

def toRing (K : Type*) [Field K] : affineFunctions K →ₗ[K] planeRing K where
  toFun a := ⟨a.val,a.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def toPlaneField (K L : Type*) [Field K] [Field L] [Algebra K L]
    [Algebra (planeRing K) L] [IsScalarTower K (planeRing K) L] :
    affineFunctions K →ₗ[K] L := (fieldEmbedding K (planeRing K) L).comp (toRing K)

omit [CharZero K] in
theorem to_field_injective : Function.Injective (toPlaneField K L) := by
  intro f g h
  have he : toRing K f = toRing K g := IsFractionRing.injective _ L h
  exact Subtype.ext (congrArg Subtype.val he)

def fractionalNumerators (K : Type*) [Field K] [Algebra (planeRing K) L]
    (z : L) (a b u v : planeRing K) : Prop :=
  (∃ s : List K, u.val = crossDenom s) ∧
  (∃ Q : K[X], Q ≠ 0 ∧ v.val = alongX Q) ∧
  z * algebraMap (planeRing K) L u = algebraMap (planeRing K) L a ∧
  z * algebraMap (planeRing K) L v = algebraMap (planeRing K) L b

omit [CharZero K] [Algebra K L] [IsScalarTower K (planeRing K) L] in
theorem grid_extension [Infinite K] {z : L} {a b u v : planeRing K}
    (h : fractionalNumerators K z a b u v) :
    ∃ c : planeRing K, algebraMap (planeRing K) L c = z := by
  obtain ⟨⟨s,hs⟩,⟨Q,hQ,hv⟩,ha,hb⟩ := h
  have e : a * v = b * u := by
    apply IsFractionRing.injective (planeRing K) L
    rw [map_mul,map_mul,← ha,← hb,mul_right_comm]
  have ex : a.val * alongX Q = b.val * crossDenom s := by
    rw [← hv,← hs]
    exact congrArg Subtype.val e
  obtain ⟨F,hF,_,h₂⟩ := extend_grid Q hQ s a.property b.property ex
  let c : planeRing K := ⟨F,hF⟩
  have hcv : c * v = b := by
    apply Subtype.ext
    change F * v.val = b.val
    rw [hv,h₂]
  have hn : algebraMap (planeRing K) L v ≠ 0 := by
    intro g
    have e' := IsFractionRing.to_map_eq_zero_iff.mp g
    apply hQ
    apply Polynomial.funext
    intro t
    rw [eval_zero]
    change alongX Q (t,0) = 0
    rw [← hv,e']
    rfl
  refine ⟨c,mul_right_cancel₀ hn ?_⟩
  rw [hb,← map_mul,hcv]

end
end BiranII
