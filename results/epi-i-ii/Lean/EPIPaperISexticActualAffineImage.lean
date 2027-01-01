import EPIPaperISexticActualAffineImageCore
import Mathlib.RingTheory.Localization.FractionRing

/-! Paper I §13.6: the function field of the actual image on the Y₀ chart.
This is the same prime quotient of the actual chart from the preceding module. -/
noncomputable section

namespace EPIPaperISexticProj

variable (K : Type*) [Field K]

abbrev AffineImageField := FractionRing (AffineImageRing K)

private theorem affineImageInclusion_injective :
    Function.Injective (affineImageInclusion K) := by
  change Function.Injective (Ideal.kerLiftAlg (affineRatMap K))
  exact Ideal.kerLiftAlg_injective (affineRatMap K)

def affineImageFieldHom : AffineImageField K →ₐ[K] RatFunc K :=
  IsFractionRing.liftAlgHom (K := AffineImageField K)
    (g := affineImageInclusion K) (affineImageInclusion_injective K)

theorem affineImageFieldHom_algebraMap (a : AffineImageRing K) :
    affineImageFieldHom K (algebraMap (AffineImageRing K) (AffineImageField K) a) =
      affineImageInclusion K a := by
  let g : AffineImageRing K →ₐ[K] RatFunc K := affineImageInclusion K
  have hg : Function.Injective g := affineImageInclusion_injective K
  change IsFractionRing.lift (A := AffineImageRing K) (K := AffineImageField K) (g := g.toRingHom)
      hg (algebraMap (AffineImageRing K) (AffineImageField K) a) = g a
  exact IsFractionRing.lift_algebraMap (A := AffineImageRing K) (K := AffineImageField K)
    (g := g.toRingHom) hg a

theorem affineImageFieldHom_mkX (j : Fin 2) :
    affineImageFieldHom K
        (algebraMap (AffineImageRing K) (AffineImageField K)
          (Ideal.Quotient.mk (affineImageIdeal K) (MvPolynomial.X j))) =
      if j = 0 then EPIPaperISexticRational.f K else EPIPaperISexticRational.g K := by
  rw [affineImageFieldHom_algebraMap]
  exact (Ideal.kerLiftAlg_mk (affineRatMap K) (MvPolynomial.X j)).trans
    (affineRatMap_coordinates K j)

private def affineImageFieldGenerator (j : Fin 2) : AffineImageField K :=
  algebraMap (AffineImageRing K) (AffineImageField K)
    (Ideal.Quotient.mk (affineImageIdeal K) (MvPolynomial.X j))

theorem affineImageFieldHom_surjective [CharZero K] :
    Function.Surjective (affineImageFieldHom K) := by
  have hzero : affineImageFieldHom K (affineImageFieldGenerator K 0) =
      EPIPaperISexticRational.f K :=
    (affineImageFieldHom_mkX K (0 : Fin 2)).trans (ite_eq_left rfl)
  have hone : affineImageFieldHom K (affineImageFieldGenerator K 1) =
      EPIPaperISexticRational.g K :=
    (affineImageFieldHom_mkX K (1 : Fin 2)).trans (ite_eq_right (by decide))
  have hRange : IntermediateField.adjoin K
      ({EPIPaperISexticRational.f K, EPIPaperISexticRational.g K} : Set (RatFunc K)) ≤
      (affineImageFieldHom K).fieldRange := by
    apply IntermediateField.adjoin_le_iff.mpr
    intro x hx
    rcases Set.mem_insert_iff.mp hx with h | h
    · rw [h]
      exact AlgHom.mem_fieldRange.mpr ⟨affineImageFieldGenerator K 0, hzero⟩
    · rw [Set.mem_singleton_iff.mp h]
      exact AlgHom.mem_fieldRange.mpr ⟨affineImageFieldGenerator K 1, hone⟩
  rw [EPIPaperISexticRational.coordinates_adjoin_top] at hRange
  intro x
  have hx : x ∈ (⊤ : IntermediateField K (RatFunc K)) := by simp
  exact AlgHom.mem_fieldRange.mp (hRange hx)

def affineImageFractionEquiv [CharZero K] :
    AffineImageField K ≃ₐ[K] RatFunc K :=
  AlgEquiv.ofBijective (affineImageFieldHom K)
    ⟨(affineImageFieldHom K).injective, affineImageFieldHom_surjective K⟩

end EPIPaperISexticProj
