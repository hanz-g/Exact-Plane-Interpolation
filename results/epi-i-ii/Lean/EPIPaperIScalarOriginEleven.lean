import EPIPaperIScalarOriginNet

/-! The net of the conormal line and its marked hyperplanes supply the four windows in the fixed-precision criterion. -/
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

variable {U : X.Opens} {T : X.Modules}

open EPI.Elliptic.ProductTest EPI.Elliptic.TateLine
open scoped Pointwise
variable {i j x d N : ℕ} {S : Type*} [Field S] [Algebra K S]
open EPI.Elliptic.MarkedChart
variable {H J : InvertibleSheaf X}
variable {F : Type*} [NormedField F] [CompleteSpace F] [CharZero F] [IsUltrametricDist F]
    [Algebra F S] {q p A B : Fˣ} {G R : LineBundleClass X} (u : FrameUnits S)
variable {c u} (hq : ‖(q:F)‖ < 1)
variable [IsProper (X ↘ Spec (.of K))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]
    [ConnectedSpace X] (r : c.HasRankAtEleven u) {e : ℕ}

include hq r in
theorem LineAtlas.OriginNet.eleven
    (f : c.OriginNet u x q p (normalFactor A p N)) : c.Eleven x N S q p A := by
  obtain ⟨s,k⟩ := (LineAtlas.CubicFlags.flex hq r f).choose (J:=powerLine P 3)
    (c.p.powLine 3) (powerLine_class P 3)
  obtain ⟨t₀,g₀⟩ := f.pencil hq r 0 (by decide)
  obtain ⟨t₁,g₁⟩ := f.pencil hq r 1 (by decide)
  obtain ⟨w,m⟩ := (LineAtlas.CubicFlags.residual hq r f (d:=initial N)
    (by unfold initial;omega) (by unfold initial;omega)).choose
    (J:=scalarLine P M L (x+initial N) 0) (scalarBasis c.p c.d c.l (x+initial N) 0)
    (by rw [scalar_class,Nat.sub_zero,pow_zero,mul_one,pow_add];ac_rfl)
  obtain ⟨v,h,h₀,h₁,h₂⟩ := independent_frames u.pointed u.parameter t₀ t₁ w (initial N)
  refine ⟨v,s,?_,?_,?_⟩
  · rw [h];exact k
  · intro j l
    interval_cases j
    · rw [quadraticAt,h,h₀];exact g₀
    · rw [quadraticAt,h,h₁];exact g₁
  · rw [systemAt,h,h₂]
    exact m

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
