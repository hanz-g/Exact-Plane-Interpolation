import EPIPaperISectionCurveDegree
import EPIPaperICommonRuledEuler

/-! The conormal degree and the Euler rank on either strict transform from the actual normal cohomology. -/
namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
open TauCeti.SymmetricAlgebra (homogeneousSubmodule)
universe u v

open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti EPI.NativeSymmetricLineSheaf EPI.NativeSymmetricLineQuotient
open EPI.NativeSymmetricLineGlobalFilteredDivision
open scoped TensorProduct AlgebraicGeometry
variable {X : Scheme.{u}} {D V W T : X.Modules}
variable {U O : X.Opens} {m : ℕ}

open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open TopologicalSpace


open EPI.Incidence.Coble.CurveEuler
variable {K : Type u} [Field K] [X.Over (Spec (.of K))]
    {a b : ℤ}

open EPI.ActualNormalConnecting EPI.Incidence.Coble.SectionCurve
open AlgebraicGeometry.Scheme.IdealSheafData
attribute [local instance] overClosed
variable {I : X.IdealSheafData} {r : ℕ}
    [IsProper (I.subscheme ↘ Spec (.of K))] [SmoothOfRelativeDimension 1 (I.subscheme ↘ Spec (.of K))]
    [ConnectedSpace I.subscheme]

theorem conormal_degree (h : NormalData K I r)
    (e : On (I.subschemeι ≫ X ↘ Spec (.of K)) a) :
    (conormalBundle h.cartier).eulerDegree K = r + a := by
  have d : (conormalBundle h.cartier).dual.eulerDegree K = - (r:ℤ) - a := h.degree e
  rw [degree_dual] at d
  omega

theorem conormal_rank (h : NormalData K I r)
    (e : On (I.subschemeι ≫ X ↘ Spec (.of K)) a)
    (R : conormalRows I) [R.E.IsQuasicoherent] (L : InvertibleSheaf I.subscheme) (n : ℕ) :
    (n+1:ℤ)*(n*(r+a) + 2*(L.eulerDegree K + a)) ≤
      2*(Module.finrank K Γ(symPow R.E n ⊗ L.obj,⊤):ℤ) := by
  have o : Value K (O I.subscheme) 2 a := e
  have u := same_euler (InvertibleSheaf.trivialObjIsoUnit I.subscheme) o
  rw [← conormal_degree h e]
  exact euler_rank (M:=conormalBundle h.cartier) R.short u.euler L n

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
