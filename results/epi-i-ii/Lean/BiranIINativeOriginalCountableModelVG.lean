import AuditBiranIINativeOrderedPowerBaseChangeLiteral
import AuditBiranIINativeCountableGenericBasicOpensLiteral
import EPINativeOrderedCountableConfiguration

/-! A single countable family of actual dense opens on the given
original ordered configuration over K forces that exact original
field marking to project to the generic point of its actual chosen
countable model. The given original generic arc qF ensures that this
generic point belongs to the distinct-locus. The family works for
every original target roster in its intersection, is dense even
on K-rational configurations, and is independent of all line classes.
This makes no claim about uniform old-line numerical invariance. -/
namespace BiranII.NativeOriginalCountableModelVG
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open BiranII.NativeOrderedSchemePower BiranII.NativeOrderedDistinctConfiguration
open EPI.NativeOrderedCountableConfiguration
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_original_countable_model_vg
    (k K F : Type u) [Field k] [Countable k]
    [Field K] [Uncountable K] [IsAlgClosed K] [Algebra k K] [Field F]
    {Y₀ Y : Scheme.{u}} (p₀ : Y₀ ⟶ Spec (.of k)) (p : Y ⟶ Spec (.of K))
    [GeometricallyIntegral p₀] [LocallyOfFiniteType p₀] [IsSeparated p₀]
    [GeometricallyIntegral p] [LocallyOfFiniteType p] [IsSeparated p]
    (b : Y ⟶ Y₀) (H : IsPullback b p p₀ (Spec.map (CommRingCat.ofHom (algebraMap k K))))
    (n : ℕ) (qF : Spec (.of F) ⟶ orderedPower p₀ n)
    (hF : qF (genericPoint (Spec (.of F))) = (by
      let _ : IsIntegral (orderedPower p₀ n) := actual_orderedPower_integral k p₀ n
      exact genericPoint (orderedPower p₀ n)))
    (hDistinctF : qF (genericPoint (Spec (.of F))) ∈ orderedDistinctOpen p₀ n) :
    ∃ (g : orderedPower p n ⟶ orderedPower p₀ n)
      (U : (orderedPower p₀ n).Opens),
      IsPullback g (orderedGround p n) (orderedGround p₀ n)
        (Spec.map (CommRingCat.ofHom (algebraMap k K))) ∧
      Function.Surjective g ∧ IsAffineOpen U ∧
      Countable {f : Γ(orderedPower p₀ n,U) // f ≠ 0} ∧
      (∀ d : {f : Γ(orderedPower p₀ n,U) // f ≠ 0},
        Dense (↑(g ⁻¹ᵁ (orderedPower p₀ n).basicOpen d.1) : Set (orderedPower p n))) ∧
      (∀ W : (orderedPower p n).Opens, W ≠ ⊥ →
        ∃ q : Spec (.of K) ⟶ orderedPower p n,
          q ≫ orderedGround p n = 𝟙 _ ∧
          q (IsLocalRing.closedPoint K) ∈ W ∧
          ∀ d : {f : Γ(orderedPower p₀ n,U) // f ≠ 0},
            q (IsLocalRing.closedPoint K) ∈ g ⁻¹ᵁ (orderedPower p₀ n).basicOpen d.1) ∧
      (∀ q : Spec (.of K) ⟶ orderedPower p n, q ≫ orderedGround p n = 𝟙 _ →
        (∀ d : {f : Γ(orderedPower p₀ n,U) // f ≠ 0},
          q (IsLocalRing.closedPoint K) ∈ g ⁻¹ᵁ (orderedPower p₀ n).basicOpen d.1) →
        (q ≫ g) ≫ orderedGround p₀ n = Spec.map (CommRingCat.ofHom (algebraMap k K)) ∧
        (q ≫ g) (genericPoint (Spec (.of K))) = (by
          let _ : IsIntegral (orderedPower p₀ n) := actual_orderedPower_integral k p₀ n
          exact genericPoint (orderedPower p₀ n)) ∧
        q (genericPoint (Spec (.of K))) ∈ orderedDistinctOpen p n ∧
        (q ≫ g) (genericPoint (Spec (.of K))) ∈ orderedDistinctOpen p₀ n ∧
        (∀ i, (q ≫ g) ≫ orderedProjection p₀ n i =
          (q ≫ orderedProjection p n i) ≫ b)) := by
  classical
  let _ : IsIntegral (orderedPower p₀ n) := actual_orderedPower_integral k p₀ n
  let _ : IsIntegral (orderedPower p n) := actual_orderedPower_integral K p n
  let _ : LocallyOfFiniteType (orderedGround p₀ n) := actual_orderedGround_locallyOfFiniteType p₀ n
  let _ : LocallyOfFiniteType (orderedGround p n) := actual_orderedGround_locallyOfFiniteType p n
  obtain ⟨g,hPB,hS,hP,hD⟩ :=
    BiranII.NativeOrderedPowerBaseChange.Literal.literal_actual_native_ordered_power_field_basechange
      k K p₀ p b H n
  obtain ⟨U,hU,_,hC,hN,hChar⟩ :=
    BiranII.NativeCountableGenericBasicOpens.Literal.literal_actual_native_countable_generic_open_pullback
      k (orderedGround p₀ n) g hS
  let δ := {f : Γ(orderedPower p₀ n,U) // f ≠ 0}
  let _ : Countable δ := hC
  let O (d : δ) : (orderedPower p n).Opens := g ⁻¹ᵁ (orderedPower p₀ n).basicOpen d.1
  have hDense (d : δ) : Dense (↑(O d) : Set (orderedPower p n)) :=
    (O d).isOpen.dense ((Opens.ne_bot_iff_nonempty (O d)).mp (hN d))
  have hηD : genericPoint (orderedPower p₀ n) ∈ orderedDistinctOpen p₀ n := by
    rw [← hF]
    exact hDistinctF
  refine ⟨g,U,hPB,hS,hU,hC,hDense,?_,?_⟩
  · intro W hW
    let G : Option δ → (orderedPower p n).Opens :=
      fun d => match d with | none => W | some x => O x
    have hG (d : Option δ) : G d ≠ ⊥ := by
      cases d with
      | none => exact hW
      | some d => exact hN d
    obtain ⟨q,hq,hqO⟩ := EPI.NativeCountableOpenPoint.actual_native_countable_open_rational_point
      K (orderedGround p n) G hG
    exact ⟨q,hq,hqO none,fun d => hqO (some d)⟩
  · intro q hq hOpen
    have hClosed : (IsLocalRing.closedPoint K : ↥(Spec (.of K))) =
        genericPoint (Spec (.of K)) := Subsingleton.elim (α := PrimeSpectrum K) _ _
    have hGen : (q ≫ g) (genericPoint (Spec (.of K))) = genericPoint (orderedPower p₀ n) := by
      change g (q (genericPoint (Spec (.of K)))) = _
      rw [← hClosed]
      exact (hChar (q (IsLocalRing.closedPoint K))).mpr hOpen
    have hGround : (q ≫ g) ≫ orderedGround p₀ n =
        Spec.map (CommRingCat.ofHom (algebraMap k K)) := by
      rw [Category.assoc,hPB.w,← Category.assoc,hq,Category.id_comp]
    have hDist : (q ≫ g) (genericPoint (Spec (.of K))) ∈ orderedDistinctOpen p₀ n := by
      rw [hGen]
      exact hηD
    refine ⟨hGround,hGen,(hD q).mpr hDist,hDist,?_⟩
    intro i
    rw [Category.assoc,hP,← Category.assoc]

end
end BiranII.NativeOriginalCountableModelVG
