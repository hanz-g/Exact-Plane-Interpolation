import EPIPaperISectionCurveImage

/-! On a rigid linear system all nonzero sections cut the identical closed subscheme. -/
namespace EPI.Incidence.Coble.SectionCurve
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open EPI.Incidence.Coble.Copies (SpecOf)
open Scheme.IdealSheafData Scheme.Modules
open TauCeti.AlgebraicGeometry
open EPI.Incidence.Coble.Hypersurface (principal)
open EPI.Incidence.Coble.PlaneBase (ofRing)
universe u
variable {X Y : Scheme.{u}} {R S : Type u} [CommRing R] [CommRing S]

open TauCeti.AlgebraicGeometry.LineBundleClass
open EPI.ActualNormalConnecting
variable {K : Type u} [Field K] [X.Over (Spec (.of K))]
variable [IsIntegral X] {I J : X.IdealSheafData}

omit [IsIntegral X] in
theorem rigid (L : InvertibleSheaf X) (d : Module.finrank K Γ(L.obj,⊤) = 1)
    {s t : Γ(L.obj,⊤)} (hs : s ≠ 0) (ht : t ≠ 0) :
    L.zeroIdealSheaf s = L.zeroIdealSheaf t := by
  have h := (finrank_eq_one_iff_of_ne_zero t ht).mp d
  obtain ⟨a,u⟩ := Submodule.mem_span_singleton.mp
    (show s ∈ Submodule.span K {t} from h.symm ▸ Submodule.mem_top)
  have ha : a ≠ 0 := fun z => hs (u.symm.trans (by rw [z,zero_smul]))
  let b := Units.map (baseRingToGlobalSections K X).toMonoidHom (Units.mk0 a ha)
  rw [← u]
  exact L.zeroIdealSheaf_units_smul b t

end
end EPI.Incidence.Coble.SectionCurve
