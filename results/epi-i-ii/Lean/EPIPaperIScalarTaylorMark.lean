import EPIPaperIScalarMarkInvariance

/-! Any frame at the crossing computes the projective constant coefficients of the original branch, without a condition on its speed. -/
namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
open CategoryTheory MonoidalCategory AlgebraicGeometry TopologicalSpace
open TauCeti Hartogs Scheme.IdealSheafData
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf LineBundleClass)
open EPI.NativeSymmetricLineSheaf EPI.NativeSymmetricLineQuotient
open EPI.NativeSymmetricLineGlobalFilteredDivision
open EPI.Elliptic EPI.Elliptic.Scalar
open scoped AlgebraicGeometry
universe u
variable {X : Scheme.{u}} {m : ℕ} {M L P : InvertibleSheaf X}
    {K : Type u} [Field K] [X.Over (Spec (.of K))]
    {I : X.IdealSheafData} (c : LineAtlas K I P M L)
attribute [local instance] openAlgebra

variable {U : X.Opens} {T : X.Modules} {r : ℕ}

open EPI.Elliptic.ProductTest EPI.Elliptic.TateLine
open scoped Pointwise
variable {i j x d N : ℕ} {S : Type*} [Field S] [Algebra K S]
open TauCeti.AlgebraicGeometry.LineBundleClass (mk)
open Module
open EPI.Elliptic.MarkedCubic
variable {E H J : InvertibleSheaf X}
open Branch Lift
variable {p : RationalSection K I} {u : (I.support : Set X) ⊆ U}
local notation "res" => PowerSeries.constantCoeff

theorem LineAtlas.taylor_mark [IsProper (X ↘ Spec (.of K))]
    {v : Fin 3 → Γ((powerLine M 3).obj,⊤)} {n : Mark K}
    {f : LineFrame (powerLine M 3).obj U} (h : ReadsMark p u f v n) :
    MarkValues n (res (c.originRead (v 0))) (res (c.originRead (v 1)))
      (res (c.originRead (v 2))) := by
  have : AlgebraicGeometry.IsNoetherian X :=
    TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType (X ↘ Spec (.of K))
  have b := c.t.support p c.b
  have k := h.change b (c.d.powLine 3)
  have e (z) : res (c.originRead z) = p.residue b ((c.d.powLine 3).read z) :=
    c.t.residue_value p c.b b c.affine _
  rw [e,e,e]
  exact k

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
