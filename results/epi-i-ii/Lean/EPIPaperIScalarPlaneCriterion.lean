import EPIPaperIScalarCompareNet

/-! It suffices to compare the net |3O| at P and to match the pencils of lines through O and the degree-one representative of the residual twist times O. -/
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

def LineAtlas.MarkedPlane (c : LineAtlas K I P M L) (S : Type*) [Field S]
    [Algebra K S] [Algebra F S] (x : ℕ) (q p A : Fˣ) : Prop :=
  ∃ (u : FrameUnits S) (l : c.CubicReading u q p),
    l.AtPoint (LineBundleClass.mk M) (-1) ∧
    l.AtPoint (LineBundleClass.mk M * (LineBundleClass.mk L * LineBundleClass.mk P^x)) (-1*A)

include b h a hI hP hM hq in
theorem LineAtlas.plane_origin
    (k : LineBundleClass.mk P * LineBundleClass.mk D.toInvertibleSheaf = 1)
    (e : c.MarkedPlane S x q p A) :
    ∃ u : FrameUnits S, c.OriginNet u x q p A := by
  obtain ⟨v,l,f,w⟩ := e
  have z := LineAtlas.rank_eleven b h D a hI v
  refine ⟨v,l.net hM hq z,?_,?_,?_⟩
  · have j := l.pencil hq z hM f
    rw [pow_succ (LineBundleClass.mk M),mul_div_cancel_right,pow_succ (-1:Fˣ),
      mul_div_cancel_right] at j
    exact j
  · exact l.pencil hq z hM (l.crossing D a hI hP hq k)
  · have j := l.pencil hq z hM w
    rw [marked_ratio,marked_ratio] at j
    exact j

include b h a hI hP hM hq in
theorem LineAtlas.plane_eleven
    (k : LineBundleClass.mk P * LineBundleClass.mk D.toInvertibleSheaf = 1)
    (e : c.MarkedPlane S x q p (normalFactor A p N)) : c.Eleven x N S q p A := by
  obtain ⟨v,f⟩ := LineAtlas.plane_origin b h D a hI hP hM hq k e
  exact f.eleven hq (LineAtlas.rank_eleven b h D a hI v)

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
