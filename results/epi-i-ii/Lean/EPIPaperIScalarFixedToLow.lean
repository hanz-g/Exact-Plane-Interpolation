import EPIPaperIScalarFixedPrecision

/-! Fixed precision implies the three low-degree comparisons at every required precision. No compatibility of lifted units beyond the three initial lines is needed. -/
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

include b h a hI hP hM hL in
theorem LineAtlas.eleven_low (hq : ‖(q:F)‖ < 1) (e : c.Eleven x N S q p A) (r : ℕ) :
    c.LowThrough r x N S q p A := by
  obtain ⟨v,t,l,m,k⟩ := e
  obtain ⟨φ,y,z,g⟩ := c.eleven_lifts v b h D a hI hP hq t l
  have f (j : ℕ) (hj : j ≤ 1) := g (quadraticLine P M j) (quadraticBasis c.p c.d j) 2
    ((-p⁻¹)^2 * p^j) (v.quadratic j) (v.trace.isUnit.mul (v.ratio.isUnit.pow j))
    (by rw [small_degree hP hM (by omega)];norm_num) (by decide) (by decide) (m j hj)
  have w : (scalarLine P M L (x+initial N) 0).eulerDegree K = initial N := by
    have t := scalar_degree (m:=x+initial N) hP hM hL ⟨0,by omega⟩
    simpa only [Nat.cast_add,add_comm (x:ℤ),add_sub_cancel_right] using t
  obtain ⟨s₀,k₀⟩ := f 0 (by decide)
  obtain ⟨s₁,k₁⟩ := f 1 (by decide)
  obtain ⟨s₂,k₂⟩ := g _ (scalarBasis c.p c.d c.l (x+initial N) 0) _ _ _
    (v.factor_unit _ _) w (by unfold initial;omega) (by unfold initial;omega) k
  obtain ⟨u,h₀,h₁,h₂,h₃⟩ := independent_frames y z s₀ s₁ s₂ (initial N)
  refine ⟨u,?_,?_⟩
  · intro i hi
    interval_cases i
    · rw [quadraticAt,h₀,h₁];exact k₀ r
    · rw [quadraticAt,h₀,h₂];exact k₁ r
  · rw [systemAt,h₀,h₃]
    exact k₂ r

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
