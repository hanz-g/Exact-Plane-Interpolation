import BiranIIActualDNCPolynomialChartSurjective
import BiranIIAffineBaseChangeFrame

/-! The one-sided inverse in the τ-localization. The base ring is integral and τ is nonzero. No evaluation at τ = 0 is used. -/
namespace BiranII
open AlgebraicGeometry MvPolynomial
noncomputable section
universe u
variable {R : Type u} [CommRing R] [IsDomain R] (τ : R) (hτ : τ ≠ 0)

theorem firstDNCActualPolyToChart_injective : Function.Injective (firstDNCActualPolyToChart τ hτ) := by
  let A := firstDNCPoly R
  let j := firstDNCOriginalCenter τ
  let t := firstDNCTauIndex τ hτ
  let L := Localization.Away t.val
  let old : A →+* L := algebraMap A L
  let B := j.affineBlowup t.val L
  let e := reesActualChartToAffineBlowup j t
  let q : actualReesChart j t →ₐ[A] L := B.val.comp e.toAlgHom
  let φ := firstDNCActualPolyToChart τ hτ
  let g : A →+* L := old.comp (firstDNCScaleOriginal τ)
  have hτval : t.val = (C τ : A) := rfl
  have hFix : firstDNCScaleOriginal τ t.val = t.val :=
    (congrArg (firstDNCScaleOriginal τ) hτval).trans
      ((firstDNCScaleOriginal_C τ τ).trans hτval.symm)
  have hg : g t.val = old t.val := congrArg old hFix
  have huOld : IsUnit (old t.val) := IsLocalization.Away.algebraMap_isUnit t.val
  have hu : IsUnit (g t.val) := (congrArg (fun z : L => IsUnit z) hg).mpr huOld
  let lift : L →+* L := IsLocalization.Away.lift t.val hu
  have hLift (a : A) : lift (old a) = old (firstDNCScaleOriginal τ a) :=
    IsLocalization.Away.lift_eq t.val hu a
  have ht : lift (old t.val) = old t.val := (hLift t.val).trans (congrArg old hFix)
  have hfrac (i : Fin 2) : lift (TauCeti.Localization.divBy (X i : A) t.val : L) = old (X i) := by
    apply huOld.mul_right_inj.mp
    let f := (TauCeti.Localization.divBy (X i : A) t.val : L)
    calc
      old t.val * lift f = lift (old t.val) * lift f := congrArg (fun z => z * lift f) ht.symm
      _ = lift (old t.val * f) := (map_mul lift _ _).symm
      _ = lift (old (X i)) := congrArg lift
        (TauCeti.Localization.algebraMap_mul_divBy (S := L) (X i : A) t.val)
      _ = old (firstDNCScaleOriginal τ (X i)) := hLift (X i)
      _ = old (t.val * X i) := congrArg old
        ((firstDNCScaleOriginal_X τ i).trans (congrArg (fun z : A => z * X i) hτval.symm))
      _ = old t.val * old (X i) := map_mul old _ _
  have hMap : (lift.comp q.toRingHom).comp φ = old := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change lift (q (firstDNCActualPolyToChart τ hτ (C c))) = old (C c)
      rw [firstDNCActualPolyToChart_C, q.commutes, hLift, firstDNCScaleOriginal_C]
    · intro i
      change lift (q (firstDNCActualPolyToChart τ hτ (X i))) = old (X i)
      rw [firstDNCActualPolyToChart_X]
      have hr : q (firstDNCActualRatio τ hτ i) =
          (TauCeti.Localization.divBy (X i : A) t.val : L) := by
        change ((e (reesChartRatio j t (firstDNCVarIndex τ i)) : L)) =
          TauCeti.Localization.divBy (firstDNCVarIndex τ i).val t.val
        exact reesActualChart_ratio_value j t (firstDNCVarIndex τ i)
      exact (congrArg lift hr).trans (hfrac i)
  have hOld : Function.Injective old := affineChartChange_away_coeff_injective t.val t.property.2
  intro a b hab
  apply hOld
  exact (RingHom.congr_fun hMap a).symm.trans
    ((congrArg (fun z => lift (q z)) hab).trans (RingHom.congr_fun hMap b))

end
end BiranII
