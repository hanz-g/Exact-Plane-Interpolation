import BiranIIGridExtension

/-! Characterization of sections away from the marked fibres by
numerator bounds, without assuming polynomial extension as input. -/
namespace BiranII
open Polynomial LinearMap
noncomputable section
variable {K ι : Type*} [Field K] [CharZero K] {L : Type*}
  [Field L] [Algebra K L] [Algebra (planeRing K) L] [IsScalarTower K (planeRing K) L]
  [IsFractionRing (planeRing K) L]

def towardsInfinity (K : Type*) [Field K] [Algebra (planeRing K) L] (d : ℕ) (z : L) : Prop :=
  ∃ a b u v : planeRing K, fractionalNumerators K z a b u v ∧
    ∃ P : K[X], P ≠ 0 ∧ (∀ w : K × K, u.val w = P.eval w.2) ∧
      degreeAtMost (d+P.natDegree) a.val

omit [CharZero K] [IsFractionRing (planeRing K) L] in
theorem trivial_grid (f : affineFunctions K) :
    fractionalNumerators K (toPlaneField K L f) (toRing K f) (toRing K f) 1 1 := by
  refine ⟨⟨[],rfl⟩,⟨1,one_ne_zero,?_⟩,?_,?_⟩
  · funext p
    rw [alongX,eval_one]
    rfl
  · rw [map_one,mul_one]
    rfl
  rw [map_one,mul_one]
  rfl

theorem towards_iff (d : ℕ) (z : L) :
    towardsInfinity K d z ↔ z ∈ (atInfinity K d).map (toPlaneField K L) := by
  let _ : Infinite K := Infinite.of_injective Nat.cast Nat.cast_injective
  constructor
  · rintro ⟨a,b,u,v,h,P,hp,hu,he⟩
    obtain ⟨c,hc⟩ := grid_extension h
    have e : c * u = a := by
      apply IsFractionRing.injective (planeRing K) L
      rw [map_mul,hc,h.2.2.1]
    let t : affineFunctions K := ⟨c.val,c.property⟩
    refine ⟨t,(infinity_iff d t).mpr ⟨P,hp,?_⟩,hc⟩
    have eq : t.val * (fun w => P.eval w.2) = a.val := by
      rw [← show u.val = (fun w => P.eval w.2) from funext hu]
      exact congrArg Subtype.val e
    rw [eq]
    exact he
  rintro ⟨f,hf,rfl⟩
  refine ⟨_,_,_,_,trivial_grid (L := L) f,1,one_ne_zero,fun w => ?_,?_⟩
  · rw [eval_one]
    rfl
  rw [natDegree_one,Nat.add_zero]
  exact hf

end
end BiranII
