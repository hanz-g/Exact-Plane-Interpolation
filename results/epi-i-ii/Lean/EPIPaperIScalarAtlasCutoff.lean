import EPIPaperIScalarLineOrder

/-! On a simple pointed atlas the first degree plus one coefficients distinguish all sections of each scalar line. -/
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

open TauCeti.AlgebraicGeometry.LineBundleClass (mk)
variable [IsIntegral X] [IsProper (X ↘ Spec (.of K))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]


structure LineAtlas.Simple : Prop where
  supported : (I.support : Set X) ⊆ c.domain
  simple : SimpleIdeal K (I.ideal ⟨c.domain,c.affine⟩)
  parameter : ∃ u : Γ(X,c.domain), c.t.taylor c.b u = PowerSeries.X

theorem LineAtlas.cutoff [QuasiSeparatedSpace X] (d : I.IsEffectiveCartier)
    (a : c.Simple) (i : Fin (m+1)) (x : Γ((scalarLine P M L m i.val).obj,⊤))
    (o : PowerSeries.X ^ r ∣ c.read i x)
    (h : (scalarLine P M L m i.val).eulerDegree K + r * d.toInvertibleSheaf.eulerDegree K < 0) :
    x = 0 := by
  obtain ⟨u,e⟩ := a.parameter
  exact frame_order d a.supported c.affine (scalarBasis c.p c.d c.l m i.val) x
    (a.simple.reflect (fun _ z => c.t.trace c.b c.affine z) e o) h

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
