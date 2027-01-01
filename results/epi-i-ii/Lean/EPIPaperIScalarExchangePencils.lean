import EPIPaperIScalarClassCancel

/-! Ratios of two pencils translate compared systems of degree at least three. All operations take place on the same jet ring. -/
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

include hq r

theorem LineAtlas.ClassImage.remove_at (g : c.ClassImage u q p G A 2)
    (k : c.ClassImage u q p Y a₀ (d+2)) (v : 2 ≤ d) (l : d ≤ 6)
    (e : G*R = Y) (j : A*B = a₀) : c.ClassImage u q p R B d := by
  subst Y a₀
  exact g.remove hq r k v l

theorem LineAtlas.ClassImage.exchange_pencils (g : c.ClassImage u q p G A 2)
    (k : c.ClassImage u q p Y a₀ 2) (w : c.ClassImage u q p R B d)
    (v : 3 ≤ d) (l : d ≤ 6) (e : G*Z = Y*R) (j : A*b₀ = a₀*B) :
    c.ClassImage u q p Z b₀ d :=
  g.remove_at hq r (k.by_pencil hq r w v (by omega)) (by omega) l e j

theorem LineAtlas.ClassImage.four (g : c.ClassImage u q p (G^2) (A^2) 2)
    (k : c.ClassImage u q p (G^3) (A^3) 3) : c.ClassImage u q p (G^4) (A^4) 4 := by
  have t := k.multiply hq r k (by decide) (by decide) (short_cubic hq S _ _ _)
  exact g.remove_at (d:=4) hq r t (by decide) (by decide)
    (by rw [← pow_add,← pow_add]) (by rw [← pow_add,← pow_add])

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
