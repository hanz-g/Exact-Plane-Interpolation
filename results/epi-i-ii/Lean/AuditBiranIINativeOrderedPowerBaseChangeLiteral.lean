import BiranIINativeOrderedPowerBaseChange
import BiranIINativeOrderedDistinctConfiguration
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.FunctionField

namespace BiranII.NativeOrderedPowerBaseChange.Literal
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.NativeOrderedSchemePower BiranII.NativeOrderedDistinctConfiguration
set_option autoImplicit false
noncomputable section
universe u

/-- The actual ordered power of the given original field model has a
Cartesian, surjective arrow to the ordered power of the actual descended
model. Exact ordered projections preserve the actual marked points and
the distinct-point condition on each field marking. -/
theorem literal_actual_native_ordered_power_field_basechange
    (k K : Type u) [Field k] [Field K] [Algebra k K]
    {X X' : Scheme.{u}} (p : X ⟶ Spec (.of k)) (p' : X' ⟶ Spec (.of K))
    [IsSeparated p] [IsSeparated p']
    (b : X' ⟶ X)
    (H : IsPullback b p' p (Spec.map (CommRingCat.ofHom (algebraMap k K)))) (n : ℕ) :
    ∃ g : orderedPower p' n ⟶ orderedPower p n,
      IsPullback g (orderedGround p' n) (orderedGround p n)
        (Spec.map (CommRingCat.ofHom (algebraMap k K))) ∧
      Function.Surjective g ∧
      (∀ i, g ≫ orderedProjection p n i = orderedProjection p' n i ≫ b) ∧
      (∀ (q : Spec (.of K) ⟶ orderedPower p' n),
        q (genericPoint (Spec (.of K))) ∈ orderedDistinctOpen p' n ↔
        (q ≫ g) (genericPoint (Spec (.of K))) ∈ orderedDistinctOpen p n) := by
  let a := Spec.map (CommRingCat.ofHom (algebraMap k K))
  obtain ⟨g,hPB,hP⟩ := actual_native_ordered_power_basechange p p' a b H n
  have ha : Surjective a := ⟨fun y => ⟨genericPoint (Spec (.of K)),
    Subsingleton.elim (α := PrimeSpectrum k) _ y⟩⟩
  let _ : Surjective g := MorphismProperty.of_isPullback (P := @Surjective) hPB.flip ha
  refine ⟨g,hPB,g.surjective,hP,?_⟩
  intro q
  rw [actual_field_point_in_configuration_iff p' n q,
    actual_field_point_in_configuration_iff p n (q ≫ g)]
  have hRead (j : Fin n) :
      (q ≫ g) ≫ orderedProjection p n j = (q ≫ orderedProjection p' n j) ≫ b := by
    rw [Category.assoc,hP,← Category.assoc]
  constructor
  · intro hinj i j hij
    apply hinj
    apply H.hom_ext
    · exact (hRead i).symm.trans (hij.trans (hRead j))
    · calc
        (q ≫ orderedProjection p' n i) ≫ p' = q ≫ orderedGround p' n :=
          (Category.assoc _ _ _).trans (congrArg (fun z => q ≫ z) (orderedProjection_ground p' n i))
        _ = (q ≫ orderedProjection p' n j) ≫ p' :=
          ((Category.assoc _ _ _).trans
            (congrArg (fun z => q ≫ z) (orderedProjection_ground p' n j))).symm
  · intro hinj i j hij
    apply hinj
    exact (hRead i).trans
      ((congrArg (fun z => z ≫ b) hij).trans (hRead j).symm)

end
end BiranII.NativeOrderedPowerBaseChange.Literal
