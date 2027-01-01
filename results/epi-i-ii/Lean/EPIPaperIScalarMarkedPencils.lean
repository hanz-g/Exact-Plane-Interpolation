import EPIPaperIScalarExchangePencils

/-! Swap one copy of the origin for one copy of the crossing at a time using the two pencils in the cubic net. -/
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

theorem swap_power {C : Type*} [CommGroup C] (m z : C) (i j : ℕ) :
    m^3/z * (m^i*z^(j+1)) = m^2 * (m^(i+1) * z^j) := by
  rw [pow_succ z j,← mul_assoc (m^i),← mul_assoc,div_mul_eq_mul_div,div_mul_cancel,
    pow_succ m i,show m^3 = m^2*m by rw [pow_succ]]
  ac_rfl

include hq r

theorem LineAtlas.ClassImage.swap (g : c.ClassImage u q p (G^2) (A^2) 2)
    (k : c.ClassImage u q p (G^3/R) (A^3/B) 2)
    (w : c.ClassImage u q p (G^d) (A^d) d) (v : 3 ≤ d) (l : d ≤ 6)
    (j : ℕ) (y : j ≤ d) :
    c.ClassImage u q p (G^(d-j) * R^j) (A^(d-j)*B^j) d := by
  induction j with
  | zero => simpa using w
  | succ j ih =>
    have o := ih (by omega)
    apply k.exchange_pencils hq r g o v l
    · rw [swap_power,show d-(j+1)+1 = d-j by omega]
    · rw [swap_power,show d-(j+1)+1 = d-j by omega]

theorem LineAtlas.ClassImage.replace_all (g : c.ClassImage u q p (G^2) (A^2) 2)
    (k : c.ClassImage u q p (G^3/R) (A^3/B) 2)
    (w : c.ClassImage u q p (G^d) (A^d) d) (v : 3 ≤ d) (l : d ≤ 6) :
    c.ClassImage u q p (R^d) (B^d) d := by
  simpa using g.swap hq r k w v l d le_rfl

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
