import EPIPaperIScalarCubicFlags

/-! Both quadratic pencils are recovered from the quartic by canceling the pencil through the crossing. No separate comparison of their sections is used. -/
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
variable (f : c.CubicFlags u q p G R Z A B t₀)

theorem quadratic_swap {C : Type*} [CommGroup C] (m z : C) (j : ℕ) (k : j ≤ 1) :
    m^3/z * (z^(2-j)*m^j) = m^(4-(1-j))*z^(1-j) := by
  rw [show 2-j = 1-j+1 by omega,pow_succ z,mul_comm (z^(1-j)),mul_assoc z,← mul_assoc,
    div_mul_cancel,show 4-(1-j) = 3+j by omega,pow_add]
  ac_rfl

include hq r f in
theorem LineAtlas.CubicFlags.quadratic (j : ℕ) (l : j ≤ 1) :
    c.ClassImage u q p (R^(2-j)*G^j) (B^(2-j)*A^j) 2 := by
  have m := f.origin.four hq r f.net
  have k := f.origin.swap hq r f.mark m (by decide) (by decide) (1-j) (by omega)
  exact f.mark.remove_at hq r k (by decide) (by decide)
    (quadratic_swap G R j l) (quadratic_swap A B j l)

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
