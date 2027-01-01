import EPI.CollisionRankChanges

/-! The restriction at an odd center is the leading form divided by its actual nonzero edge product. -/
namespace EPI.Quartet
open EPIOneMarkedRees EPI.PolynomialJet EPI.MarkedCenter EPI.PlaneLine BiranII
open MvPolynomial Module
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {a b c d : K × K} {m : ℕ} {f g : R K}

open EPI.Leading EPI.Collision LinearMap

def unmul {u : R K} (hu : u ≠ 0) (V : Submodule K (R K)) :
    multiple u V ≃ₗ[K] V :=
  (Submodule.equivMapOfInjective (LinearMap.mulLeft K u)
    (fun _ _ h => mul_left_cancel₀ hu h) V).symm

theorem unmul_formula {u : R K} (hu : u ≠ 0) {V : Submodule K (R K)} (x : multiple u V) :
    u * (unmul hu V x).val = x.val :=
  congrArg Subtype.val ((unmul hu V).symm_apply_apply x)

namespace Cluster
variable {V U I : Type*} [AddCommGroup V] [Module K V] [AddCommGroup U] [Module K U]

abbrev Odd (q : I → Cluster K) :=
  {i : I // (q i).v.core.even = false ∧ 4 ≤ (q i).v.core.h}

def fixed (q : Cluster K) := q.v.G q.a q.b q.c q.d 0
def H (q : Cluster K) := forms K q.v.core.h

theorem fixed_ne (q : Cluster K) : q.fixed ≠ 0 := q.v.G_ne q.general _

theorem first_allowed (q : Cluster K) (ho : q.v.core.even = false) :
    q.allowed q.v.l = multiple q.fixed q.H := by
  unfold allowed
  rw [← q.v.local_symbol q.general,q.v.odd_symbol q.general ho]
  rfl

variable (C : V →ₗ[K] U) (q : I → Cluster K) (F : I → ∀ j, V →ₗ[K] Layer K j)

def numerator (i : Odd q) :
    ker (T C q F 0) →ₗ[K] R K :=
  (form K (q i.val).v.l).comp ((F i.val (q i.val).v.l).comp (ker (T C q F 0)).subtype)

theorem numerator_mem (i : Odd q) (x : ker (T C q F 0)) :
    numerator C q F i x ∈ multiple (q i.val).fixed (q i.val).H := by
  rw [← (q i.val).first_allowed i.property.1]
  exact ((central C q F x.val).mp x.property).2 i.val _

def restriction (i : Odd q) :
    ker (T C q F 0) →ₗ[K] (q i.val).H :=
  (unmul (q i.val).fixed_ne (q i.val).H).toLinearMap.comp
    ((numerator C q F i).codRestrict _ (numerator_mem C q F i))

theorem restriction_value (i : Odd q) (x : ker (T C q F 0)) :
    (q i.val).fixed * (restriction C q F i x).val =
      form K (q i.val).v.l (F i.val (q i.val).v.l x.val) :=
  unmul_formula (q i.val).fixed_ne (V:=(q i.val).H)
    ⟨_,numerator_mem C q F i x⟩

theorem restriction_zero (i : Odd q) (x : ker (T C q F 0)) :
    restriction C q F i x = 0 ↔ F i.val (q i.val).v.l x.val = 0 := by
  have v := restriction_value C q F i x
  constructor
  · intro h
    apply form_injective K (q i.val).v.l
    rw [← v,h,map_zero]
    exact mul_zero _
  · intro h
    apply Subtype.ext
    apply mul_left_cancel₀ (q i.val).fixed_ne
    rw [v,h,map_zero]
    exact (mul_zero _).symm

theorem stronger (S : Finset (Odd q)) (x : ker (T C q F 0)) :
    x ∈ strengthened (restriction C q F) S ↔
    ∀ i : S, F i.val.val (q i.val.val).v.l x.val = 0 := by
  rw [strengthened,Submodule.mem_iInf]
  exact forall_congr' fun i => mem_ker.trans (restriction_zero C q F i.val x)

end Cluster

end
end EPI.Quartet
