import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Section
import EPIPaperISectionCurveConnected

/-! Restricting the other curve to a Cartier branch produces the original section, scheme-theoretically. -/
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


open EPI.ActualNormalConnecting
open TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Coble.CurveEuler (On HasGenus O)
variable {K : Type u} [Field K] [X.Over (Spec (.of K))]
variable {I : X.IdealSheafData} {a : ℤ} {b : ℕ}

variable {J : X.IdealSheafData}

theorem trace_section {t : Y ⟶ X} (e : I ⊔ J = t.ker) :
    ∃ s : Y ⟶ J.subscheme, s ≫ J.subschemeι = t ∧ I.comap J.subschemeι = s.ker := by
  have h : J.subschemeι.ker ≤ t.ker := by rw [ker_subschemeι,← e]; exact le_sup_right
  let s := IsClosedImmersion.lift J.subschemeι t h
  have hs : s ≫ J.subschemeι = t := IsClosedImmersion.lift_fac _ _ h
  refine ⟨s,hs,?_⟩
  have r := Scheme.Hom.comap_ker_comp_of_isClosedImmersion (𝟙 J.subscheme) J.subschemeι
  rw [Category.id_comp,ker_subschemeι,Scheme.Hom.ker_eq_bot_of_isIso] at r
  rw [← Scheme.Hom.comap_ker_comp_of_isClosedImmersion s J.subschemeι,hs,← e,
    comap_sup,r,sup_bot_eq]

end
end EPI.Incidence.Coble.SectionCurve
