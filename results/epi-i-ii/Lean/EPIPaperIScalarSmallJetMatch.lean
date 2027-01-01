import EPIPaperIScalarElevenProducts

/-! For degrees between two and four, a one-sided comparison of eleven-coefficient windows yields equality over the common field. -/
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
local notation "PS" => PowerSeries S
open CurveEuler (HasGenus)
variable (u : FrameUnits S)
    [IsIntegral X] [IsProper (X ↘ Spec (.of K))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))] [QuasiSeparatedSpace X]
    {s : Copies.SpecOf K ⟶ X}
    (b : s ≫ X ↘ Spec (.of K) = 𝟙 _) (h : HasGenus (X ↘ Spec (.of K)) 1)
    (D : I.IsEffectiveCartier) (a : c.Simple) (hI : D.toInvertibleSheaf.eulerDegree K = -1)
    (hP : P.eulerDegree K = 1) (hM : M.eulerDegree K = 1) (hL : L.eulerDegree K = -(x:ℤ))
variable {F : Type*} [NormedField F] [CompleteSpace F] [CharZero F] [IsUltrametricDist F]
    [Algebra F S] {q p A : Fˣ}
open EPI.Elliptic.MarkedChart
variable {H J : InvertibleSheaf X}

include b h a hI in
theorem LineAtlas.small_jets (g : LineFrame H.obj c.domain) (hq : ‖(q:F)‖ < 1)
    {t : PS} (v : IsUnit t) (w : H.eulerDegree K = d) (hd : 0 < d) (l : d < 11)
    (j : ProductTest.window S 11 u.φ t (LinearMap.range (c.expand g)) ≤
      slice S 11 (germs q p A d)) :
    JetsEqual (MarkedChart.chart u.φ t (LinearMap.range (c.expand g))) (whole S q p A d) := by
  have e := slice_theta hq S hd l p A
  let _ : Module.Finite S (slice S 11 (germs q p A d)) :=
    Module.finite_of_finrank_pos (by omega)
  exact jets_of_window (Submodule.eq_of_le_of_finrank_eq j
    ((c.rank_line u b h D a hI (Y:=H) g v w hd l).trans e.symm))


end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
