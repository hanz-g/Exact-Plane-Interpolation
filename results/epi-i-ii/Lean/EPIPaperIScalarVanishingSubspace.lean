import EPIPaperICommonGermPeriodEquations

/-! A subspace with a common vanishing order lies in the image of the actual Cartier twist. In positive residual degree this bounds its dimension without any trivialization of the twist. -/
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


include b h a hI in
theorem LineAtlas.vanishing_bound (g : LineFrame H.obj c.domain)
    (k : (r:ℤ) < H.eulerDegree K) (V : Submodule K Γ(H.obj,⊤))
    (v : ∀ z ∈ V, X₀^r ∣ c.expand g z) :
    (finrank K V : ℤ) ≤ H.eulerDegree K - r := by
  let T : InvertibleSheaf X := H ⊗ (TauCeti.isEffectiveCartier_pow D r).toInvertibleSheaf
  have e : T.eulerDegree K = H.eulerDegree K - r := by
    rw [← LineBundleClass.eulerDegree_mk]
    unfold T
    rw [LineBundleClass.mk_tensorObj,LineBundleClass.mk_toInvertibleSheaf_pow D r,
      LineBundleClass.eulerDegree_mul_of_smooth,class_pow,LineBundleClass.eulerDegree_mk,
      LineBundleClass.eulerDegree_mk,hI,mul_neg_one,sub_eq_add_neg]
  have n : (finrank K Γ(T.obj,⊤) : ℤ) = H.eulerDegree K - r := by
    have f := line_rank b h T e (by omega)
    omega
  let _ : Module.Finite K Γ(T.obj,⊤) := Module.finite_of_finrank_pos (by omega)
  let j : Γ(T.obj,⊤) →ₗ[K] Γ(H.obj,⊤) := linear K (includeIdeal H.obj (I^r))
  have w : V ≤ LinearMap.range j := by
    intro z hz
    obtain ⟨y,l⟩ := a.parameter
    have u := a.simple.reflect (fun _ i => c.t.trace c.b c.affine i) l (v z hz)
    obtain ⟨x,p,_⟩ := lift_ideal (I^r) (vector H) z (restrict_power_zero I a.supported c.affine g z u)
    exact ⟨x,p⟩
  have t := (Submodule.finrank_mono w).trans (LinearMap.finrank_range_le j)
  omega

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
