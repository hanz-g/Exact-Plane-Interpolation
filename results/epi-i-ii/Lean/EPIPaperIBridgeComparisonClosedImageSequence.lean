import EPIPaperIBridgeComparisonRestrictedIdeal

/-! The inverse image ideal on the closed scheme has exactly the expected kernel upstairs -/
namespace EPI.Incidence.Coble.TwoWeights.BridgeComparison
noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
universe u
variable {S X C : Scheme.{u}} (k : S ⟶ X) (J : X.IdealSheafData)
variable [IsClosedImmersion k] (h : k.ker ≤ J)

theorem restrict_exact (U : X.Opens) (hU : IsAffineOpen U) (s : Γ(J.sheaf,U)) :
    (restrict k J).app U s = 0 ↔ s ∈ Set.range ((k.ker.sheafHomOfLE h).app U) := by
  rw [k.ker.mem_range_sheafHomOfLE_app_iff h]
  let A : X.affineOpens := ⟨U,hU⟩
  have he : k.ker.sections U = RingHom.ker (k.app U).hom :=
    (k.ker.sections_eq_ideal A).trans (k.ker_apply A)
  rw [he]
  change _ ↔ k.app U (J.sheafι.app U s) = 0
  constructor
  · intro t
    exact ((restrict_section k J s).symm.trans
      ((congrArg (fun x => (J.comap k).sheafι.app (k ⁻¹ᵁ U) x) t).trans
        (map_zero (ConcreteCategory.hom ((J.comap k).sheafι.app (k ⁻¹ᵁ U))))))
  · intro t
    exact (J.comap k).sheafι_app_injective _
      (((restrict_section k J s).trans t).trans
        (map_zero (ConcreteCategory.hom ((J.comap k).sheafι.app (k ⁻¹ᵁ U)))).symm)

theorem restrict_zero : k.ker.sheafHomOfLE h ≫ restrict k J = 0 := by
  apply Scheme.Modules.hom_ext_of_isAffineOpen
  intro U hU
  ext x
  exact (restrict_exact k J h U hU _).mpr ⟨x,rfl⟩

theorem closed_ideal_sequence :
    (ShortComplex.mk (k.ker.sheafHomOfLE h) (restrict k J) (restrict_zero k J h)).ShortExact := by
  refine ShortComplex.ShortExact.mk' ?_ (inferInstanceAs (Mono (k.ker.sheafHomOfLE h)))
    (restrict_epi k J)
  apply ShortComplex.exact_of_isBasis_sectionsFunctor _ X.isBasis_affineOpens
  intro U hU
  rw [ShortComplex.moduleCat_exact_iff]
  intro s hs
  exact (restrict_exact k J h U hU s).mp hs

end
end EPI.Incidence.Coble.TwoWeights.BridgeComparison
