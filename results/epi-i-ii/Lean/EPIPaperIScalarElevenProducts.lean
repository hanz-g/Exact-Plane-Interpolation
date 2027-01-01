import EPIPaperIScalarElevenInjective

/-! Apply the degree bound to two copies of the marked cubic line and any line of degree at most four. -/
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

def LineAtlas.cubicRead :=
  c.expand (c.p.powLine 3)

def LineAtlas.netChart (t : PS) :=
  MarkedChart.chart u.φ t (LinearMap.range c.cubicRead)

include a hI hP in
theorem LineAtlas.eleven_products (g : LineFrame J.obj c.domain)
    {t z : PS} (v : IsUnit t) (y : IsUnit z) (w : J.eulerDegree K ≤ 4) :
    SeparatedAt (c.netChart u t * c.netChart u t *
      MarkedChart.chart u.φ z (LinearMap.range (c.expand g))) := by
  let H := powerLine P 3
  let f := c.p.powLine 3
  have j : H.eulerDegree K = 3 := cubic_degree hP
  have l := chart_mul (c.tensor_read (H:=H) (J:=H) f f) u.φ t t
  have m := chart_mul (c.tensor_read (H:=H.tensorProduct H) (J:=J) (f.mulLine f) g) u.φ (t*t) z
  apply SeparatedAt.sub _ ((mul_le_mul_left l _).trans m)
  apply c.eleven_injective u D a hI (H:=(H.tensorProduct H).tensorProduct J) _
    ((v.mul v).mul y)
  rw [tensor_degree,tensor_degree,j]
  omega

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
