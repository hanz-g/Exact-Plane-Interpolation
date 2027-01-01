import EPIPaperISectionCurveRigid
import EPIPaperISectionCurveSubtract

/-! Removing a Cartier factor in a rigid residual class identifies the remaining scheme uniquely. -/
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

theorem identify (L : InvertibleSheaf X) (s : Γ(L.obj,⊤))
    (hs : s ≠ 0) (e : L.zeroIdealSheaf s = I * J)
    (h : I.IsEffectiveCartier)
    (M : InvertibleSheaf X) (m : mk M = mk L * mk h.toInvertibleSheaf)
    (d : Module.finrank K Γ(M.obj,⊤) = 1) {t : Γ(M.obj,⊤)} (ht : t ≠ 0) :
    M.zeroIdealSheaf t = J := by
  obtain ⟨_,u,f⟩ := residual_class L s hs e
  obtain ⟨z,v,rfl⟩ := (M.exists_ne_zero_zeroIdealSheaf_eq_iff J).mpr
    ⟨u,by rw [m]; exact f⟩
  exact rigid M d ht v

end
end EPI.Incidence.Coble.SectionCurve
