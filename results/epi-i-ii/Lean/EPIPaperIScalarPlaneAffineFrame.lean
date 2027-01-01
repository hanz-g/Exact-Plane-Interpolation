import EPIPaperIScalarPlaneTransversal

/-! The algebraic line at infinity is automatically a unit at the crossing from the two incidence equalities. Vanishing of all three coordinates would contradict generation there. -/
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
theorem LineAtlas.cubic_unit {z x y : PS} {m n : S}
    (w : ∀ f, ∃ l m n : S,
      PowerSeries.map (algebraMap K S) (c.originRead f) = l • z + m • x + n • y)
    (j : PowerSeries.constantCoeff x = m*PowerSeries.constantCoeff z)
    (k : PowerSeries.constantCoeff y = n*PowerSeries.constantCoeff z) : IsUnit z := by
  rw [PowerSeries.isUnit_iff_constantCoeff,isUnit_iff_ne_zero]
  intro e
  obtain ⟨f,t⟩ := c.cubic_nonvanishing b h D a hI hM
  obtain ⟨l,r,q,g⟩ := w f
  have p := PowerSeries.isUnit_iff_constantCoeff.mp (t.map
    (PowerSeries.map (algebraMap K S)))
  apply p.ne_zero
  rw [g]
  simp only [PowerSeries.smul_eq_C_mul,map_mul,map_add,j,k,e,mul_zero,add_zero]

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
