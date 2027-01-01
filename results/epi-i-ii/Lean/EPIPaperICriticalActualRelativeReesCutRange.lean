import EPIPaperICriticalActualRelativeReesChart

/-! The actual mark separator cut is the intersection of the true
degree-one chart and the inverse image of the true base separator open. -/
namespace EPIPaperI.CriticalActualRelativeReesCutRange
open AlgebraicGeometry CategoryTheory
open EPIPaperI.CriticalActualRelativeTenMarkCenter EPIPaperI.CriticalActualRelativeReesChart
open scoped AlgebraicGeometry

universe u
variable {k : Type u} [Field k]

theorem original_projection_coeff_open (p : Marks k) (r : Plane k) :
    (projection p) ⁻¹ᵁ PrimeSpectrum.basicOpen r =
      Proj.basicOpen (reesAlgebra.grade (center p))
        (algebraMap (Plane k) (reesAlgebra (center p)) r) := by
  let D : (Spec (CommRingCat.of (Plane k))).Opens := PrimeSpectrum.basicOpen r
  let G := reesAlgebra.grade (center p)
  let z := Proj.toSpecZero G
  let σ : CommRingCat.of (Plane k) ⟶ CommRingCat.of (G 0) :=
    CommRingCat.ofHom (algebraMap (Plane k) (G 0))
  let D₀ : (Spec (CommRingCat.of (G 0))).Opens :=
    PrimeSpectrum.basicOpen (algebraMap (Plane k) (G 0) r)
  have hσ : (Spec.map σ) ⁻¹ᵁ D = D₀ := SpecMap_preimage_basicOpen σ r
  have hz : z ⁻¹ᵁ D₀ = Proj.basicOpen G
      (algebraMap (Plane k) (reesAlgebra (center p)) r) := by
    simpa only [z, D₀, SetLike.GradeZero.coe_algebraMap] using
      (Proj.toSpecZero_preimage_basicOpen G (algebraMap (Plane k) (G 0) r))
  change (z ≫ Spec.map σ) ⁻¹ᵁ D = _
  exact (Scheme.Hom.comp_preimage z (Spec.map σ) D).trans
    ((congrArg (fun U : (Spec (CommRingCat.of (G 0))).Opens => z ⁻¹ᵁ U) hσ).trans hz)

/-- The chart's open-immersion witness is available to elaborate its native
opensRange already in the theorem statement, not only inside a proof. -/
instance originalCutInclusion_isOpenImmersion (p : Marks k) (i : Fin 10) (a : Fin 2) :
    IsOpenImmersion (cutInclusion p i a) := by
  let R := CommRingCat.of (Chart p i a)
  let ℓ : Spec (CommRingCat.of (Cut p i a)) ⟶ Spec R :=
    Spec.map (CommRingCat.ofHom (cutMap p i a))
  let _ : IsOpenImmersion ℓ :=
    Scheme.isOpenImmersion_SpecMap_localizationAway (R := R) (coeff p i a (separator p i))
  let _ : IsOpenImmersion (inclusion p i a) := by
    unfold inclusion
    rw [← Proj.basicOpenIsoSpec_inv_ι]
    infer_instance
  change IsOpenImmersion (ℓ ≫ inclusion p i a)
  infer_instance

theorem original_cut_opensRange (p : Marks k) (i : Fin 10) (a : Fin 2) :
    (cutInclusion p i a).opensRange =
      Proj.basicOpen (reesAlgebra.grade (center p)) (degreeOne p i a) ⊓
        ((projection p) ⁻¹ᵁ PrimeSpectrum.basicOpen (separator p i)) := by
  let D : (Spec (CommRingCat.of (Plane k))).Opens := PrimeSpectrum.basicOpen (separator p i)
  let R := CommRingCat.of (Chart p i a)
  let s : R := coeff p i a (separator p i)
  let j := inclusion p i a
  let ℓ : Spec (CommRingCat.of (Cut p i a)) ⟶ Spec R :=
    Spec.map (CommRingCat.ofHom (cutMap p i a))
  let _ : IsOpenImmersion ℓ := Scheme.isOpenImmersion_SpecMap_localizationAway (R := R) s
  let _ : IsOpenImmersion j := by
    change IsOpenImmersion (inclusion p i a)
    unfold inclusion
    rw [← Proj.basicOpenIsoSpec_inv_ι]
    infer_instance
  have hℓ : ℓ.opensRange = PrimeSpectrum.basicOpen s :=
    Scheme.Hom.opensRange_localizationAway (R := R) s
  have hj : j.opensRange = Proj.basicOpen (reesAlgebra.grade (center p)) (degreeOne p i a) :=
    Proj.opensRange_awayι _ _ _ _
  have hcomp : j ≫ projection p = Spec.map (CommRingCat.ofHom (coeff p i a)) :=
    inclusion_projection p i a
  have hpre : j ⁻¹ᵁ ((projection p) ⁻¹ᵁ D) = PrimeSpectrum.basicOpen s := by
    have h := Scheme.Hom.comp_preimage j (projection p) D
    rw [hcomp, SpecMap_preimage_basicOpen, CommRingCat.ofHom_apply] at h
    exact h.symm
  change (ℓ ≫ j).opensRange = Proj.basicOpen (reesAlgebra.grade (center p)) (degreeOne p i a) ⊓
    ((projection p) ⁻¹ᵁ D)
  exact (Scheme.Hom.opensRange_comp ℓ j).trans
    ((congrArg (fun V : (Spec R).Opens => j ''ᵁ V) (hℓ.trans hpre.symm)).trans
      ((j.image_preimage_eq_opensRange_inf ((projection p) ⁻¹ᵁ D)).trans
        (congrArg (fun V : (Proj (reesAlgebra.grade (center p))).Opens =>
          V ⊓ ((projection p) ⁻¹ᵁ D)) hj)))

end EPIPaperI.CriticalActualRelativeReesCutRange
