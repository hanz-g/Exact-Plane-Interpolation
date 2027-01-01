import EPIPaperIScalarReadFinite

/-! Nonzero pullback of the primitive section supplies the required dense open independently of the positions of the two other marks. -/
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
open TauCeti.AlgebraicGeometry
open EPI.NativeConormalRatio
variable {Y : Scheme.{u}} (q : X ⟶ Y) (M₀ : InvertibleSheaf Y)
    (z : Γ(M₀.obj,⊤))
    (a : Γ((M₀.objTensorPow 2).obj,⊤)) (d : Γ((M₀.objTensorPow 3).obj,⊤))
local notation "U₀" => M₀.obj.nonvanishingLocus z

theorem generic_open [IsIntegral X]
    (nz : q.pullbackSections M₀.obj ⊤ z ≠ 0) :
    ((q ⁻¹ᵁ U₀ : X.Opens) : Set X).Nonempty := by
  let B := (InvertibleSheaf.pullback q).obj M₀
  let v : Γ(B.obj,⊤) := q.pullbackSections M₀.obj ⊤ z
  have h : B.obj.nonvanishingLocus v = q ⁻¹ᵁ U₀ := q.nonvanishingLocus_pullbackSections z
  have e : B.obj.nonvanishingLocus v ≠ ⊥ :=
    fun k => nz ((nonvanishingLocus_eq_bot_iff v).mp k)
  by_contra k
  apply e
  rw [h]
  exact bot_unique fun x hx => (k ⟨x,hx⟩).elim

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
