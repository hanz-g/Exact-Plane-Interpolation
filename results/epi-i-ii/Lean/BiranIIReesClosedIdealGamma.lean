import BiranIIReesProjActualGamma
import BiranIIReesNonzeroChartCover
import BiranIIProjChartRestrictionIdentity
import BiranIIChartIdealSheaf

/-! The closed-subscheme restriction kernel for the extended ideal. The comparison with an invertible sheaf is separate. -/
namespace BiranII
open CategoryTheory AlgebraicGeometry
noncomputable section
universe u
variable {A : Type u} [CommRing A] (I : Ideal A)

def reesPrincipalAffineOpens (t : actualReesIndex I) : (Proj (ReesG I)).affineOpens :=
  ⟨Proj.basicOpen (ReesG I) (actualReesMonomial I t), Proj.isAffineOpen_basicOpen (ReesG I)
    (actualReesMonomial I t) (reesAlgebra.monomialDegreeOne_mem_grade t.property.1) (by decide : 0 < 1)⟩

def reesAffineCoord (t : actualReesIndex I) :
    Γ(Proj (ReesG I), (reesPrincipalAffineOpens I t).val) ≃+* actualReesChart I t :=
  (Proj.basicOpenIsoAway (ReesG I) (actualReesMonomial I t)
    (reesAlgebra.monomialDegreeOne_mem_grade t.property.1) (by decide : 0 < 1)).symm.commRingCatIsoToRingEquiv

def actualReesExtendedPower (n : ℕ) : (Proj (ReesG I)).IdealSheafData :=
  schemeExtendedIdeal (algebraMap A (reesProjGamma I)) (I ^ n)

def actualReesClosedGammaIdeal (n : ℕ) : Ideal (reesProjGamma I) :=
  RingHom.ker (actualReesExtendedPower I n).subschemeι.appTop.hom

theorem actualReesClosedGammaIdeal_eq (n : ℕ) :
    actualReesClosedGammaIdeal I n = projReadIdeal (actualReesProjRead I) n := by
  ext s
  have eqr (t : actualReesIndex I) : (actualReesProjRead I t).toRingHom =
    (reesAffineCoord I t).toRingHom.comp (affineChartRestrict (reesPrincipalAffineOpens I) t) :=
    projChartStructureRead_eq_restriction (ReesG I) (actualReesMonomial I t)
      (reesAlgebra.monomialDegreeOne_mem_grade t.property.1) (by decide : 0 < 1)
  let a₀ : A →+* Γ(Proj (ReesG I), ⊤) := algebraMap A (reesProjGamma I)
  let rs (t : actualReesIndex I) :
      Γ(Proj (ReesG I), ⊤) →+* actualReesChart I t := (actualReesProjRead I t).toRingHom
  have hh := mem_closedExtendedIdealGamma_iff a₀ (I ^ n)
    (reesPrincipalAffineOpens I) (nonzero_rees_charts_cover I) (reesAffineCoord I)
    rs eqr (show Γ(Proj (ReesG I), ⊤) from s)
  have eqA (t : actualReesIndex I) : (rs t).comp a₀ =
      algebraMap A (actualReesChart I t) :=
    RingHom.ext ((actualReesProjRead I t).commutes)
  have ht (t : actualReesIndex I) : projTwist I n t =
      (I ^ n).map ((rs t).comp a₀) := by
    rw [eqA t, Ideal.map_pow]
    rfl
  refine hh.trans (Iff.trans ?_ (mem_projReadIdeal (actualReesProjRead I) n s).symm)
  constructor <;> intro h t
  · rw [ht t]
    exact h t
  · rw [← ht t]
    exact h t

end
end BiranII
