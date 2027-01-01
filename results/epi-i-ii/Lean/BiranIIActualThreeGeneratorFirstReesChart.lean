import BiranIIReesTwoGeneratorChart

/-! The first degeneration uses three generators. Its actual τ chart is still generated, over
the original coefficient ring, by the two *original* ratios. There is no assumption of
two-generation for this first blow-up. -/
namespace BiranII
open AlgebraicGeometry CategoryTheory
noncomputable section
universe u
variable {A : Type u} [CommRing A] (I : Ideal A) (τ x y : actualReesIndex I)

theorem firstReesChart_ratio_pair_in_original_localization :
    ((reesActualChartToAffineBlowup I τ (reesChartRatio I τ x) : Localization.Away τ.val) =
      TauCeti.Localization.divBy x.val τ.val) ∧
    ((reesActualChartToAffineBlowup I τ (reesChartRatio I τ y) : Localization.Away τ.val) =
      TauCeti.Localization.divBy y.val τ.val) :=
  ⟨reesActualChart_ratio_value I τ x, reesActualChart_ratio_value I τ y⟩

theorem firstReesChart_ratio_clears_original_coordinate :
    algebraMap A (actualReesChart I τ) τ.val * reesChartRatio I τ x =
      algebraMap A (actualReesChart I τ) x.val := by
  let B := I.affineBlowup τ.val (Localization.Away τ.val)
  let e := reesActualChartToAffineBlowup I τ
  let q : actualReesChart I τ →ₐ[A] Localization.Away τ.val := B.val.comp e.toAlgHom
  apply (Subtype.val_injective.comp e.injective : Function.Injective q)
  calc
    q (algebraMap A (actualReesChart I τ) τ.val * reesChartRatio I τ x) =
        q (algebraMap A (actualReesChart I τ) τ.val) * q (reesChartRatio I τ x) := map_mul q _ _
    _ = algebraMap A (Localization.Away τ.val) τ.val * TauCeti.Localization.divBy x.val τ.val :=
      congrArg₂ (fun a b : Localization.Away τ.val => a * b) (q.commutes τ.val)
        (reesActualChart_ratio_value I τ x)
    _ = algebraMap A (Localization.Away τ.val) x.val :=
      TauCeti.Localization.algebraMap_mul_divBy (S := Localization.Away τ.val) x.val τ.val
    _ = q (algebraMap A (actualReesChart I τ) x.val) := (q.commutes x.val).symm

theorem firstReesChart_adjoin_original_ratios (hI : I = Ideal.span {τ.val,x.val,y.val}) :
    Algebra.adjoin A ({reesChartRatio I τ x, reesChartRatio I τ y} : Set (actualReesChart I τ)) = ⊤ := by
  let B := I.affineBlowup τ.val (Localization.Away τ.val)
  let e := reesActualChartToAffineBlowup I τ
  let q : actualReesChart I τ →ₐ[A] Localization.Away τ.val := B.val.comp e.toAlgHom
  have hq : Function.Injective q := Subtype.val_injective.comp e.injective
  have hB : B = Algebra.adjoin A ({TauCeti.Localization.divBy x.val τ.val,
      TauCeti.Localization.divBy y.val τ.val} : Set (Localization.Away τ.val)) := by
    change I.affineBlowup τ.val (Localization.Away τ.val) = _
    rw [Ideal.affineBlowup_eq_adjoin_of_span_eq hI.symm, Set.image_insert_eq, Set.image_pair,
      TauCeti.Localization.divBy_self, Algebra.adjoin_insert_one]
  have hx : q (reesChartRatio I τ x) = TauCeti.Localization.divBy x.val τ.val :=
    reesActualChart_ratio_value I τ x
  have hy : q (reesChartRatio I τ y) = TauCeti.Localization.divBy y.val τ.val :=
    reesActualChart_ratio_value I τ y
  have hRange : q.range = B := by
    ext z
    constructor
    · rintro ⟨w, rfl⟩
      exact (e w).property
    · intro hz
      exact ⟨e.symm ⟨z,hz⟩, congrArg Subtype.val (e.apply_symm_apply ⟨z,hz⟩)⟩
  apply Subalgebra.map_injective hq
  rw [AlgHom.map_adjoin, Set.image_pair, hx, hy, Algebra.map_top, hRange, hB]

end
end BiranII
