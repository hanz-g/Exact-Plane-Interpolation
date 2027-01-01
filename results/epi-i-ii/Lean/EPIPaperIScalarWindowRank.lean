import EPIPaperIScalarThreeWeights

/-! The dimension hypotheses in the finite multiplication argument follow on the original elliptic curve from Riemann-Roch and the degree of the marked point. -/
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
local notation "X₀" => PowerSeries.X
open CurveEuler (HasGenus)
variable (u : FrameUnits S)
    [IsIntegral X] [IsProper (X ↘ Spec (.of K))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))] [QuasiSeparatedSpace X]
    {s : Copies.SpecOf K ⟶ X}
    (b : s ≫ X ↘ Spec (.of K) = 𝟙 _) (h : HasGenus (X ↘ Spec (.of K)) 1)
    (D : I.IsEffectiveCartier) (a : c.Simple) (hI : D.toInvertibleSheaf.eulerDegree K = -1)
    (hP : P.eulerDegree K = 1) (hM : M.eulerDegree K = 1) (hL : L.eulerDegree K = -(x:ℤ))

include b h a hI in
theorem LineAtlas.rank_line {Y : InvertibleSheaf X} (g : LineFrame Y.obj c.domain)
    {t : PS} (v : IsUnit t) (w : Y.eulerDegree K = d) (p : 0 < d) (l : d < r) :
    Module.finrank S (window S r u.φ t (LinearMap.range (c.expand g))) = d := by
  have f : ∀ z, X₀^r ∣ c.expand g z → z = 0 := by
    intro z k
    obtain ⟨y,e⟩ := a.parameter
    refine frame_order (K:=K) (L:=Y) (r:=r) D a.supported c.affine g z
      (a.simple.reflect (fun _ j => c.t.trace c.b c.affine j) e k) ?_
    rw [w,hI,mul_neg_one]
    omega
  rw [window_rank S u.parameter v _ f]
  have q := line_rank b h Y w (by omega)
  omega

include b h a hI hP hM hL in
theorem LineAtlas.system_rank (p : 0 < d) (l : d < r) (k : i ≤ x+d) :
    Module.finrank S (c.systemAt u r x d i) = d := by
  apply c.rank_line u b h D a hI (Y:=scalarLine P M L (x+d) i)
    (scalarBasis c.p c.d c.l (x+d) i) (u.factor_unit d i) _ p l
  have t := scalar_degree (m:=x+d) hP hM hL ⟨i,by omega⟩
  simpa only [Nat.cast_add,add_comm (x:ℤ),add_sub_cancel_right] using t

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
