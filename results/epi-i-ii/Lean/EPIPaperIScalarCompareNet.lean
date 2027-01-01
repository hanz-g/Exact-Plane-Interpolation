import EPIPaperIScalarMarkAutomatic

/-! The same twelve coefficients identify the underlying cubic net and, after division, the marked pencils. -/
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
variable {c u} (l : c.CubicReading u q p) (hq : ‖(q:F)‖ < 1)

include b h a hI in
theorem LineAtlas.rank_eleven (v : FrameUnits S) : c.HasRankAtEleven v :=
  fun H g t _ e y r => c.rank_line v b h D a hI (Y:=H) g t.isUnit e y r

omit [QuasiSeparatedSpace X] in
include hM hq l in
theorem LineAtlas.CubicReading.net (r : c.HasRankAtEleven u) :
    c.ClassImage u q p (LineBundleClass.mk M^3) ((-1)^3) 3 := by
  refine LineAtlas.class_image (H:=powerLine M 3) hq r (c.d.powLine 3) (powerLine_class M 3)
    (by rw [← powerLine_class,LineBundleClass.eulerDegree_mk,cubic_degree hM];norm_num)
    (by decide) (by decide) l.scale ?_
  apply (window_le_iff ..).mpr
  intro z
  exact ⟨_,l.member z,(truncate_twelve (l.jets z)).symm⟩

theorem marked_ratio {C : Type*} [CommGroup C] (m v : C) : m^3/(m*v) = m^2/v := by
  rw [← div_div,pow_succ, mul_div_cancel_right]

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
