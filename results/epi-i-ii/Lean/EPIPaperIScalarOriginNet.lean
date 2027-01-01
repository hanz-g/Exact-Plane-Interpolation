import EPIPaperIScalarTwoMarkedQuadratics

/-! Specialize to the degree-three system of the conormal line and the two other marked hyperplanes. Multipliers use the coefficient recurrence convention. -/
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
local notation "PS" => PowerSeries S
open EPI.Elliptic.MarkedChart
variable {H J : InvertibleSheaf X}
variable {F : Type*} [NormedField F] [CompleteSpace F] [CharZero F] [IsUltrametricDist F]
    [Algebra F S] {q p A B : Fˣ} {G R : LineBundleClass X} (u : FrameUnits S)
variable {c u} (hq : ‖(q:F)‖ < 1)
variable [IsProper (X ↘ Spec (.of K))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]
    [ConnectedSpace X] (r : c.HasRankAtEleven u) {e : ℕ}


def LineAtlas.OriginNet (c : LineAtlas K I P M L) (u : FrameUnits S) (x : ℕ) (q p A : Fˣ) :=
  c.CubicFlags u q p (LineBundleClass.mk M) (LineBundleClass.mk P) (LineBundleClass.mk L * LineBundleClass.mk P ^ x) (-1) (-p⁻¹) A

theorem pencil_label {C : Type*} [Field C] (p : Cˣ) (j : ℕ) (k : j ≤ 1) :
    (-p⁻¹)^(2-j) * (-1:Cˣ)^j = (-p⁻¹)^2 * p^j := by
  interval_cases j
  · simp
  · rw [show 2-1 = 1 by decide,pow_one,pow_one,pow_one,pow_two,mul_assoc]
    simp

include hq r in
theorem LineAtlas.OriginNet.pencil (f : c.OriginNet u x q p A) (j : ℕ) (k : j ≤ 1) :
    ∃ t : PSˣ, ProductTest.window S 11 u.φ t.val (LinearMap.range (c.quadRead j)) ≤
      shortImage S q p ((-p⁻¹)^2*p^j) 2 := by
  have y := LineAtlas.CubicFlags.quadratic hq r f j k
  rw [pencil_label p j k] at y
  apply y.choose (J:=quadraticLine P M j) (quadraticBasis c.p c.d j)
  rw [quadraticLine,LineBundleClass.mk_tensorProduct,powerLine_class,powerLine_class]

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
