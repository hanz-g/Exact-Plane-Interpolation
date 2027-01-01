import EPIPaperIScalarLowComparison

/-! Multiply and cancel on one marked elliptic curve. The only geometric comparisons required are for two pencils and a single space of degree three or four. -/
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

include b h a hI hP hM hL in
theorem LineAtlas.low_suffices
    (hq : ‖(q:F)‖ < 1) (g : 3 ≤ N) (l : N+4 < r)
    (e : c.LowThrough r x N S q p A) : c.MatchThrough r S q p A (x+N) N := by
  obtain ⟨v,f,t⟩ := e
  have m (j : ℕ) (k : j ≤ 1) : c.quadraticAt v r j = quadraticLines S r q p j := by
    have u : Module.finrank S (quadraticLines S r q p j) = 2 :=
      slice_theta hq S (by decide) (by omega) _ _
    let _ : Module.Finite S (quadraticLines S r q p j) := Module.finite_of_finrank_pos (by omega)
    exact Submodule.eq_of_le_of_finrank_eq (f j k)
      ((c.quadratic_rank v b h D a hI hP hM (by omega) (by omega)).trans u.symm)
  have e₀ : c.systemAt v r x (initial N) 0 ≤
      residualLines S r q p (normalFactor A p N) (initial N) 0 := by
    simpa only [residualLines,pow_zero,mul_one] using t
  apply c.of_windows v
  intro i k
  have y := three_systems (B:=c.systemAt v r x) hq S p (normalFactor A p N) g l
    (fun d j hd dr w => c.system_rank v b h D a hI hP hM hL (by omega) (by omega) w)
    (fun j d i hj _ _ hi => by
      rw [← m j hj]
      exact c.system_product v hi (by omega))
    e₀ k
  rw [y,residualLines,normalFactor,div_mul_cancel]

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
