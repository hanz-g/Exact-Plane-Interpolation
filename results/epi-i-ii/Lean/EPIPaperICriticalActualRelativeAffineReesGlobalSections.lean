import EPIPaperICriticalActualRelativeAffineReesProper
import EPIPaperICriticalActualRelativeReesSectionDomain

/-! Top structure sections on the actual full-DVR Rees arm. No abstract
choice of a rational model: the fraction readback is through the literal
marked chart (i,a)=(0,0), whose native coefficient equation is used. -/
namespace EPIPaperI.CriticalActualRelativeAffineReesGlobalSections

open AlgebraicGeometry CategoryTheory
open EPIPaperI.CriticalActualRelativeTenMarkCenter
open EPIPaperI.CriticalActualRelativeReesChart
open EPIPaperI.CriticalActualRelativeAffineReesProper
open EPIPaperI.CriticalActualRelativeReesSectionDomain
open scoped AlgebraicGeometry

set_option autoImplicit false
noncomputable section
universe u
variable {k : Type u} [Field k]

abbrev ActualRees (p : Marks k) := Proj (reesAlgebra.grade (center p))

def actualTopCoeff (p : Marks k) : Plane k →+* Γ(ActualRees p, ⊤) :=
  ((Scheme.ΓSpecIso (CommRingCat.of (Plane k))).inv ≫ (projection p).appTop).hom

private abbrev d (p : Marks k) : Plane k := denominator p 0 0
private abbrev RAway (p : Marks k) := Localization.Away (d p)
private abbrev Frac (k : Type u) [Field k] := FractionRing (Plane k)

private theorem frac_denominator_unit (p : Marks k) :
    IsUnit (algebraMap (Plane k) (Frac k) (d p)) :=
  isUnit_iff_ne_zero.mpr
    (fun h ↦ original_denominator_ne_zero p 0 0 ((IsFractionRing.injective _ _) (h.trans (map_zero _).symm)))

private def awayToFrac (p : Marks k) : RAway p →+* Frac k :=
  IsLocalization.Away.lift (d p) (frac_denominator_unit p)

private theorem awayToFrac_injective (p : Marks k) : Function.Injective (awayToFrac p) := by
  apply (IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers (d p))
    (awayToFrac p)).mpr
  intro x y
  change algebraMap (Plane k) (RAway p) x = algebraMap (Plane k) (RAway p) y ↔
    IsLocalization.Away.lift (d p) (frac_denominator_unit p) (algebraMap (Plane k) (RAway p) x) =
      IsLocalization.Away.lift (d p) (frac_denominator_unit p) (algebraMap (Plane k) (RAway p) y)
  rw [IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq]
  have hi : Function.Injective (algebraMap (Plane k) (RAway p)) :=
    IsLocalization.injective (RAway p)
      (show Submonoid.powers (d p) ≤ nonZeroDivisors (Plane k) from
        powers_le_nonZeroDivisors_of_noZeroDivisors (original_denominator_ne_zero p 0 0))
  exact hi.eq_iff.trans (IsFractionRing.injective (Plane k) (Frac k)).eq_iff.symm

private def chartToFrac (p : Marks k) : Chart p 0 0 →+* Frac k :=
  (awayToFrac p).comp
    (((center p).affineBlowup (d p) (RAway p)).val.toRingHom.comp
      (reesAlgebra.awayEquivAffineBlowup (RAway p) (denominator_mem_center p 0 0)).toRingHom)

private theorem chartToFrac_injective (p : Marks k) : Function.Injective (chartToFrac p) :=
  (awayToFrac_injective p).comp
    (Subtype.val_injective.comp
      (reesAlgebra.awayEquivAffineBlowup (RAway p) (denominator_mem_center p 0 0)).injective)

private theorem chartToFrac_coeff (p : Marks k) (r : Plane k) :
    chartToFrac p (coeff p 0 0 r) = algebraMap (Plane k) (Frac k) r := by
  let _ : Algebra (Plane k) (Chart p 0 0) :=
    HomogeneousLocalization.algebra (reesAlgebra.grade (center p))
      (Submonoid.powers (degreeOne p 0 0))
  let e : Chart p 0 0 ≃ₐ[Plane k] ((center p).affineBlowup (d p) (RAway p)) :=
    reesAlgebra.awayEquivAffineBlowup (RAway p) (denominator_mem_center p 0 0)
  have he : e (coeff p 0 0 r) =
      algebraMap (Plane k) ((center p).affineBlowup (d p) (RAway p)) r := by
    change e (algebraMap (Plane k) (Chart p 0 0) r) =
      algebraMap (Plane k) ((center p).affineBlowup (d p) (RAway p)) r
    exact AlgEquiv.commutes (R := Plane k) (A₁ := Chart p 0 0)
      (A₂ := ((center p).affineBlowup (d p) (RAway p))) e r
  change awayToFrac p (↑(e (coeff p 0 0 r)) : RAway p) = _
  rw [he]
  exact IsLocalization.Away.lift_eq _ _ r

private def actualChartRead (p : Marks k) : Γ(ActualRees p, ⊤) →+* Chart p 0 0 :=
  ((inclusion p 0 0).appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of (Chart p 0 0))).hom).hom

private theorem actualChartRead_coeff (p : Marks k) (r : Plane k) :
    actualChartRead p (actualTopCoeff p r) = coeff p 0 0 r := by
  let j := inclusion p 0 0
  let A := CommRingCat.of (Plane k)
  let B := CommRingCat.of (Chart p 0 0)
  let c : A ⟶ B := CommRingCat.ofHom (coeff p 0 0)
  have h :
      (Scheme.ΓSpecIso A).inv ≫ (projection p).appTop ≫ j.appTop ≫
        (Scheme.ΓSpecIso B).hom = c := by
    rw [← Category.assoc (projection p).appTop, ← Scheme.Hom.comp_appTop,
      inclusion_projection, Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h) r

private theorem actualChartRead_injective (p : Marks k) :
    Function.Injective (actualChartRead p) := by
  let _ : IsIntegral (ActualRees p) := original_relative_rees_isIntegral p
  let j := inclusion p 0 0
  let f : Spec (CommRingCat.of (Frac k)) ⟶ Spec (CommRingCat.of (Chart p 0 0)) :=
    Spec.map (CommRingCat.ofHom (chartToFrac p))
  let x : Spec (CommRingCat.of (Chart p 0 0)) := f ⟨⊥, Ideal.isPrime_bot⟩
  let _ : IsOpenImmersion j :=
    inferInstanceAs (IsOpenImmersion (Proj.awayι (reesAlgebra.grade (center p))
      (degreeOne p 0 0) (degreeOne_mem p 0 0) Nat.one_pos))
  intro s t h
  have hst : j.appTop s = j.appTop t :=
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of (Chart p 0 0))).hom).injective h
  apply germ_injective_of_isIntegral (ActualRees p) (j x) (show j x ∈ (⊤ : (ActualRees p).Opens) from trivial)
  apply (ConcreteCategory.bijective_of_isIso (j.stalkMap x)).injective
  have hs := j.germ_stalkMap_apply (⊤ : (ActualRees p).Opens) x (by trivial) s
  have ht := j.germ_stalkMap_apply (⊤ : (ActualRees p).Opens) x (by trivial) t
  exact hs.trans ((congrArg (fun a ↦ (Spec (CommRingCat.of (Chart p 0 0))).presheaf.germ
    (j ⁻¹ᵁ (⊤ : (ActualRees p).Opens)) x (by trivial) a) hst).trans ht.symm)

def actualTopSectionsToFrac (p : Marks k) : Γ(ActualRees p, ⊤) →+* Frac k :=
  (chartToFrac p).comp (actualChartRead p)

theorem actualTopSectionsToFrac_coeff (p : Marks k) (r : Plane k) :
    actualTopSectionsToFrac p (actualTopCoeff p r) = algebraMap (Plane k) (Frac k) r :=
  (congrArg (chartToFrac p) (actualChartRead_coeff p r)).trans (chartToFrac_coeff p r)

theorem original_relative_affine_rees_top_coeff_bijective (p : Marks k)
    (hp : Function.Injective (centralMarks p)) : Function.Bijective (actualTopCoeff p) := by
  have : IsProper (projection p) := original_relative_affine_rees_projection_isProper p hp
  have : IsIntegrallyClosed (Plane k) := original_relative_DVR_plane_integrallyClosed k
  have hei : Function.Injective (actualTopSectionsToFrac p) :=
    (chartToFrac_injective p).comp (actualChartRead_injective p)
  have hcoeff : (actualTopCoeff p).IsIntegral := by
    apply RingHom.isIntegral_respectsIso.2
      (e := (Scheme.ΓSpecIso (CommRingCat.of (Plane k))).symm.commRingCatIsoToRingEquiv)
    exact isIntegral_appTop_of_universallyClosed (projection p)
  let _ : Algebra (Plane k) Γ(ActualRees p, ⊤) := (actualTopCoeff p).toAlgebra
  have hh : Algebra.IsIntegral (Plane k) Γ(ActualRees p, ⊤) :=
    algebraMap_isIntegral_iff.mp hcoeff
  let e : Γ(ActualRees p, ⊤) →ₐ[Plane k] Frac k :=
    { toRingHom := actualTopSectionsToFrac p, commutes' := actualTopSectionsToFrac_coeff p }
  constructor
  · intro r s h
    exact IsFractionRing.injective (Plane k) (Frac k)
      ((actualTopSectionsToFrac_coeff p r).symm.trans
        ((congrArg (actualTopSectionsToFrac p) h).trans (actualTopSectionsToFrac_coeff p s)))
  · intro t
    have hInt : IsIntegral (Plane k) (e t) := (Algebra.IsIntegral.isIntegral t).map e
    obtain ⟨r, hr⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hInt
    exact ⟨r, hei ((actualTopSectionsToFrac_coeff p r).trans hr)⟩

end
end EPIPaperI.CriticalActualRelativeAffineReesGlobalSections
