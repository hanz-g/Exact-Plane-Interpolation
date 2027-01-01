import EPIPaperIScalarCubicDense

/-! An affine pole computation away from the origin gives the homogeneous identity in the Taylor parameter, even if that parameter was chosen in a different chart. -/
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
open TauCeti.AlgebraicGeometry.LineBundleClass (mk)
open Module
open EPI.Elliptic.MarkedCubic
variable {E H J : InvertibleSheaf X}
variable {O V : X.Opens} {δ : Fin 6 → K}
variable {v : Fin 3 → Γ((powerLine M 3).obj,⊤)}

theorem LineAtlas.cubic_on_branch [IsIntegral X]
    {p : LineFrame (powerLine M 3).obj U} (u : (U : Set X).Nonempty)
    (h : p.Cubic v δ) :
    MarkedCubic.raw (PowerSeries.C ∘ δ)
      (c.originRead (v 0)) (c.originRead (v 1)) (c.originRead (v 2)) = 0 := by
  have k := h.dense u (c.d.powLine 3) ⟨_,c.b⟩
  let g := c.t.taylor c.b
  have a : g.toRingHom ∘ (algebraMap K Γ(X,c.domain) ∘ δ) = PowerSeries.C ∘ δ :=
    funext fun j => g.commutes (δ j)
  unfold LineFrame.Cubic at k
  have t := congrArg g.toRingHom k
  rw [map_raw,a,map_zero] at t
  exact t

theorem LineAtlas.cubic_of_ratios [IsIntegral X]
    (p : LineFrame (powerLine M 3).obj U) (u : (U : Set X).Nonempty)
    {a d : Γ(X,U)}
    (h : d^2 = algebraMap K Γ(X,U) (δ 0) + algebraMap K Γ(X,U) (δ 1)*a +
      algebraMap K Γ(X,U) (δ 2)*d + algebraMap K Γ(X,U) (δ 3)*a^2 +
      algebraMap K Γ(X,U) (δ 4)*(a*d) + algebraMap K Γ(X,U) (δ 5)*a^3)
    (x : p.read (v 1) = a*p.read (v 0)) (y : p.read (v 2) = d*p.read (v 0)) :
    MarkedCubic.raw (PowerSeries.C ∘ δ)
      (c.originRead (v 0)) (c.originRead (v 1)) (c.originRead (v 2)) = 0 :=
  c.cubic_on_branch (p:=p) u
    (from_affine (algebraMap K Γ(X,U) ∘ δ) _ _ _ (x:=a) (y:=d) h x y)

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
