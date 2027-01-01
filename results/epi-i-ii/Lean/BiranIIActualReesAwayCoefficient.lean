import BiranIIReesProjActualRead
import TauCeti.RingTheory.ReesAlgebra.AffineBlowup

/-! Apply the Rees chart calculation at the retained mark 0 of Paper I. -/
namespace BiranII.ActualReesAwayCoefficient
noncomputable section
universe u

variable {A : Type u} [CommRing A] (I : Ideal A) (t : BiranII.actualReesIndex I)

/-- Invert the coefficient of the chosen homogeneous generator in the actual
degree-zero Rees chart. The resulting equivalence is over the original base. -/
def actualReesChartAwayGeneratorEquiv :
    let B := BiranII.actualReesChart I t
    let D := Localization.Away (algebraMap A B t.val)
    let S := Localization.Away t.val
    { f : D ≃+* S // ∀ a : A, f (algebraMap B D (algebraMap A B a)) = algebraMap A S a } := by
  intro B D S
  let e : B := algebraMap A B t.val
  let θ : B ≃ₐ[A] I.affineBlowup t.val S :=
    reesAlgebra.awayEquivAffineBlowup S t.property.1
  let g : B →ₐ[A] S := (I.affineBlowup t.val S).val.comp θ.toAlgHom
  letI : Algebra B S := g.toRingHom.toAlgebra
  have hcoeff (a : A) : algebraMap B S (algebraMap A B a) = algebraMap A S a :=
    g.commutes a
  have hinc : Function.Injective (algebraMap B S) := by
    intro b c h
    change (θ b : S) = (θ c : S) at h
    exact θ.injective (Subtype.ext h)
  have hloc : IsLocalization.Away e S := by
    refine IsLocalization.Away.mk e ?_ ?_ ?_
    · change IsUnit (algebraMap B S (algebraMap A B t.val))
      rw [hcoeff]
      exact IsLocalization.Away.algebraMap_isUnit (S := S) t.val
    · intro s
      obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj t.val s
      refine ⟨n, algebraMap A B a, ?_⟩
      change s * (algebraMap B S (algebraMap A B t.val)) ^ n =
        algebraMap B S (algebraMap A B a)
      simpa only [hcoeff] using ha
    · intro b c h
      exact ⟨0, by simpa only [pow_zero, one_mul] using hinc h⟩
  let E : D ≃ₐ[B] S := IsLocalization.algEquiv (Submonoid.powers e) D S
  exact ⟨E.toRingEquiv, fun a => (E.commutes (algebraMap A B a)).trans (hcoeff a)⟩

theorem actualReesChartAwayGeneratorEquiv_on_original_coeff (a : A) :
    let B := BiranII.actualReesChart I t
    let D := Localization.Away (algebraMap A B t.val)
    (actualReesChartAwayGeneratorEquiv I t).val (algebraMap B D (algebraMap A B a)) =
      algebraMap A (Localization.Away t.val) a :=
  (actualReesChartAwayGeneratorEquiv I t).property a

end
end BiranII.ActualReesAwayCoefficient
