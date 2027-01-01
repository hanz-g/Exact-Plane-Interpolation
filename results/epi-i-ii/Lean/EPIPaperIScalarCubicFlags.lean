import EPIPaperIScalarMarkedPencils

/-! The net and its three marked pencils. G is the origin line, R the crossing line, Z the degree-zero residual. Their theta labels follow the identical group operations. -/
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
variable {Y Z T₀ : LineBundleClass X} {a₀ b₀ t₀ : Fˣ}

structure LineAtlas.CubicFlags (c : LineAtlas K I P M L) (u : FrameUnits S)
    (q p : Fˣ) (G R Z : LineBundleClass X) (A B t₀ : Fˣ) : Prop where
  net : c.ClassImage u q p (G^3) (A^3) 3
  origin : c.ClassImage u q p (G^2) (A^2) 2
  mark : c.ClassImage u q p (G^3/R) (A^3/B) 2
  third : c.ClassImage u q p (G^2/Z) (A^2/t₀) 2

variable (f : c.CubicFlags u q p G R Z A B t₀)

include hq r f

theorem LineAtlas.CubicFlags.flex :
    c.ClassImage u q p (R^3) (B^3) 3 :=
  f.origin.replace_all hq r f.mark f.net (by decide) (by decide)

theorem LineAtlas.CubicFlags.residual (l : 3 ≤ d) (v : d ≤ 4) :
    c.ClassImage u q p (Z*R^d) (t₀*B^d) d := by
  have j : c.ClassImage u q p (G^d) (A^d) d := by
    interval_cases d
    · exact f.net
    · exact f.origin.four hq r f.net
  exact f.third.exchange_pencils hq r f.origin
    (f.origin.replace_all hq r f.mark j l (by omega)) l (by omega)
    (by rw [← mul_assoc,div_mul_cancel]) (by rw [← mul_assoc,div_mul_cancel])

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
