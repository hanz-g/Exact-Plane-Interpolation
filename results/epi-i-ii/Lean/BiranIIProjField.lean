import BiranIIReesPair
import BiranIIProjOrder

/-! Embed each nonempty degree-zero Rees localization into the actual
fraction field, through the TauCeti comparison. -/
namespace BiranII
noncomputable section
universe u
variable {A : Type u} [CommRing A] (I : Ideal A)

abbrev projIndex := {f : A // f ∈ I ∧ f ≠ 0}

abbrev projChart (t : projIndex I) :=
  HomogeneousLocalization.Away (reesAlgebra.grade I)
    (reesAlgebra.monomialDegreeOne t.property.1)

variable (L : Type u) [Field L] [Algebra A L] [IsFractionRing A L]

def projFieldEquiv (t : projIndex I) : projChart I t ≃ₐ[A] reesChart I t.val L :=
  (reesAlgebra.awayEquivAffineBlowup (Localization.Away t.val) t.property.1).trans
    (tauChartEquiv (Localization.Away t.val) L t.property.2 t.property.1)

def projFieldMap (t : projIndex I) : projChart I t →ₐ[A] L :=
  (reesChart I t.val L).val.comp (projFieldEquiv I L t).toAlgHom

theorem projFieldMap_injective (t : projIndex I) :
    Function.Injective (projFieldMap I L t) := by
  intro a b he
  exact (projFieldEquiv I L t).injective (Subtype.ext he)

theorem projFieldMap_mem (t : projIndex I) (b : projChart I t) :
    projFieldMap I L t b ∈ reesChart I t.val L :=
  (projFieldEquiv I L t b).property

end
end BiranII
