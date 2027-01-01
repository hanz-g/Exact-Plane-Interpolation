import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.AlgebraicGeometry.Properties

/-! A nonempty Proj of a graded domain is integral. This supplies the ambient scheme hypothesis of the restriction lemma. -/
namespace BiranII
open AlgebraicGeometry CategoryTheory
noncomputable section
universe u
variable {C : Type u} {σ : Type*} [CommRing C] [IsDomain C] [SetLike σ C]
    [AddSubgroupClass σ C] (G : ℕ → σ) [GradedRing G]

theorem nonempty_integral_proj [Nonempty (Proj G)] : IsIntegral (Proj G) := by
  classical
  let x : Proj G := Classical.choice inferInstance
  let eta : ProjectiveSpectrum G :=
    ⟨⊥, by rw [HomogeneousIdeal.toIdeal_bot]; infer_instance,
      fun h => x.not_irrelevant_le (h.trans bot_le)⟩
  have hc : closure ({eta} : Set (ProjectiveSpectrum G)) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro z
    exact (ProjectiveSpectrum.le_iff_mem_closure G eta z).mp
      (show eta.asHomogeneousIdeal ≤ z.asHomogeneousIdeal from bot_le)
  have irre : IsIrreducible (Set.univ : Set (Proj G)) := by
    change IsIrreducible (Set.univ : Set (ProjectiveSpectrum G))
    rw [← hc]
    exact isIrreducible_singleton.closure
  have : IrreducibleSpace (Proj G) := { isPreirreducible_univ := irre.2, toNonempty := inferInstance }
  have (z : Proj G) : _root_.IsReduced ((Proj G).presheaf.stalk z) := by
    let J := z.asHomogeneousIdeal.toIdeal
    have : J.IsPrime := z.isPrime
    let T := HomogeneousLocalization.AtPrime G J
    have : _root_.IsReduced T := isReduced_of_injective
      (algebraMap T (Localization.AtPrime J)) (HomogeneousLocalization.val_injective _)
    exact isReduced_of_injective (Proj.stalkIso G z).hom.hom
      (Proj.stalkIso G z).commRingCatIsoToRingEquiv.injective
  have : IsReduced (Proj G) := isReduced_of_isReduced_stalk _
  exact isIntegral_of_irreducibleSpace_of_isReduced _

end
end BiranII
