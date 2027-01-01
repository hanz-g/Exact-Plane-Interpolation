import EPIPaperIScalarClassImages

/-! Recognize an image from one-sided inclusion in dimensions one through ten. -/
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
open EPI.Elliptic.MarkedChart
variable {H J : InvertibleSheaf X}
variable {F : Type*} [NormedField F] [CompleteSpace F] [CharZero F] [IsUltrametricDist F]
    [Algebra F S] {q p A B : Fˣ} {G R : LineBundleClass X} (u : FrameUnits S)
variable {c u} (hq : ‖(q:F)‖ < 1)

def LineAtlas.HasRankAtEleven (c : LineAtlas K I P M L) (u : FrameUnits S) : Prop :=
  ∀ (H : InvertibleSheaf X) (f : LineFrame H.obj c.domain) (t : PSˣ) (d : ℕ),
    H.eulerDegree K = d → 0 < d → d < 11 →
      Module.finrank S (ProductTest.window S 11 u.φ t.val (LinearMap.range (c.expand f))) = d

include hq in
theorem LineAtlas.class_image (r : c.HasRankAtEleven u)
    (f : LineFrame H.obj c.domain) (k : LineBundleClass.mk H = G)
    (w : LineBundleClass.eulerDegree K G = d) (v : 0 < d) (l : d < 11) (t : PSˣ)
    (h : ProductTest.window S 11 u.φ t.val (LinearMap.range (c.expand f)) ≤
      shortImage S q p A d) : c.ClassImage u q p G A d := by
  have z : H.eulerDegree K = d := by rw [← LineBundleClass.eulerDegree_mk,k,w]
  have e := slice_theta hq S v l p A
  let _ : Module.Finite S (shortImage S q p A d) :=
    Module.finite_of_finrank_pos (e.symm ▸ v)
  exact ⟨w,H,f,t,k,Submodule.eq_of_le_of_finrank_eq h ((r H f t d z v l).trans e.symm)⟩

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
