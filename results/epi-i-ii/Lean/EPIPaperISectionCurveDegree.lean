import TauCeti.AlgebraicGeometry.LineBundle.Degree
import EPIPaperISectionCurveNormal

/-! Self-intersection is the Euler degree of the normal line. Compute it by rigidity and the obstruction rank. -/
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

abbrev normalLine (h : I.IsEffectiveCartier) : InvertibleSheaf I.subscheme :=
  InvertibleSheaf.dual ((InvertibleSheaf.pullback I.subschemeι).obj h.toInvertibleSheaf)

theorem normalLine_eq (h : I.IsEffectiveCartier) : (normalLine h).obj = normal I := by
  rw [normalLine,InvertibleSheaf.dual_obj,InvertibleSheaf.pullback_obj_obj,
    IsEffectiveCartier.toInvertibleSheaf_obj]

theorem NormalData.degree (h : NormalData K I b)
    (e : On (I.subschemeι ≫ X ↘ Spec (.of K)) a) :
    (normalLine h.cartier).eulerDegree K = -(b : ℤ) - a := by
  have v : CurveEuler.Value K (O I.subscheme) 2 a := e
  have := h.rigid
  rw [InvertibleSheaf.eulerDegree,normalLine_eq,v.euler,eulerCharBelow_two,
    Module.finrank_zero_of_subsingleton,h.rank]
  simp

end
end EPI.Incidence.Coble.SectionCurve
