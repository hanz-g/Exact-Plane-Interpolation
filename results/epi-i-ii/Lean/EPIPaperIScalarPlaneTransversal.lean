import EPIPaperIScalarPrescribedJets

/-! Any three series spanning all algebraic line expansions already contain a transverse line. No separate immersion hypothesis is needed on the marked curve. -/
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

open TauCeti.AlgebraicGeometry.LineBundleClass (mk)
open Module LinearMap


include b h a hI hM in
theorem LineAtlas.cubic_transverse {z x y : PS}
    (w : ∀ f, ∃ l m n : S,
      PowerSeries.map (algebraMap K S) (c.originRead f) = l • z + m • x + n • y) :
    Transverse z x y := by
  obtain ⟨s,k⟩ := c.exact_order b h D a hI (H:=powerLine M 3) (r:=1)
    (c.d.powLine 3) (by rw [cubic_degree hM];norm_num)
  obtain ⟨l,m,n,e⟩ := w s
  exact ⟨l,m,n,by rw [← e];exact k.rebase le_rfl _ (by simp) (by simp)⟩

include b h a hI hM in
theorem LineAtlas.cubic_nonvanishing :
    ∃ f, IsUnit (c.originRead f) := by
  obtain ⟨s,k⟩ := c.exact_order b h D a hI (H:=powerLine M 3) (r:=0)
    (c.d.powLine 3) (by rw [cubic_degree hM];norm_num)
  exact ⟨s,MarkedChart.order_zero.mp k⟩

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
