import EPIEllipticMarkedChartPencilGenerators

/-! Every algebraic pencil of degree two has two independent expansions after extension of scalars and contains a unit before extension. -/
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
local notation "X₀" => PowerSeries.X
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
open EPI.Elliptic.TateLine
variable {v : Fˣ} {E : InvertibleSheaf X} {hq : ‖(q:F)‖ < 1}


include b h a hI in
theorem LineAtlas.pencil_input (S : Type*) [Field S] [Algebra K S] (f : LineFrame H.obj c.domain)
    (j : H.eulerDegree K = 2) :
    finrank S (extendedLine S (LinearMap.range (c.expand f))) = 2 ∧
      ∃ y, IsUnit (c.expand f y) := by
  constructor
  · have p : ∀ z, X₀^3 ∣ c.expand f z → z = 0 := by
      intro z k
      obtain ⟨y,l⟩ := a.parameter
      refine frame_order (K:=K) (L:=H) (r:=3) D a.supported c.affine f z
        (a.simple.reflect (fun _ i => c.t.trace c.b c.affine i) l k) ?_
      rw [j,hI];norm_num
    rw [full_rank S _ p]
    have l := line_rank b h H j (by omega)
    omega
  obtain ⟨y,t⟩ := c.exact_order b h D a hI (H:=H) (r:=0) f (by omega)
  exact ⟨y,MarkedChart.order_zero.mp t⟩

include a hI in
theorem LineAtlas.mark_order (f : LineFrame E.obj c.domain)
    (k : E.eulerDegree K = 1) (y : Γ(E.obj,⊤)) (v : y ≠ 0) :
    ∃ i ≤ 1, AtOrder i (c.expand f y) := by
  by_cases w : X₀ ∣ c.expand f y
  · exact ⟨1,le_rfl,order_of_dvd (by rwa [pow_one])
      (c.degree_one_order D a hI (H:=E) f k y v)⟩
  rw [PowerSeries.X_dvd_iff] at w
  exact ⟨0,by decide,MarkedChart.order_zero.mpr
    (PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr w))⟩

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
