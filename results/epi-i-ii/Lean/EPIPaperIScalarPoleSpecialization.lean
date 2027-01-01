import EPIPaperIScalarTraceSpecialization

/-! A trait section contained in the original chart determines both coordinates on the generic fibre, in the original order. -/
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
variable (i : (pullback q).obj (M₀.objTensorPow 3).obj ≅ (powerLine M 3).obj)
open Branch Lift
variable {R : Type u} [CommRing R] (β : R →+* K)
    (Q : Spec (.of R) ⟶ Y) (p : RationalSection K I)
    (eqn : p.x ≫ q = Spec.map (CommRingCat.ofHom β) ≫ Q)
local notation "U₀" => M₀.obj.nonvanishingLocus z

def traitMark (w : ⊤ ≤ Q ⁻¹ᵁ U₀) : R × R :=
  (evalTrait Q w (native_conormal_power_ratio M₀ z 2 (by decide) a),
   evalTrait Q w (native_conormal_power_ratio M₀ z 3 (by decide) d))

include eqn in
theorem poleMark_base (w : ⊤ ≤ Q ⁻¹ᵁ U₀)
    (u : (I.support : Set X) ⊆ (q ⁻¹ᵁ U₀ : X.Opens)) :
    poleMark q M₀ z a d p u = Prod.map β β (traitMark M₀ z a d Q w) :=
  Prod.ext (trace_base q β Q p eqn w u _) (trace_base q β Q p eqn w u _)

include eqn in
theorem section_chart [IsSeparated (X ↘ Spec (.of K))] {W : Y.Opens}
    (w : ⊤ ≤ Q ⁻¹ᵁ W) : (I.support : Set X) ⊆ (q ⁻¹ᵁ W : X.Opens) := by
  apply p.contains (w:=IsLocalRing.closedPoint K)
  change (p.x ≫ q) (IsLocalRing.closedPoint K) ∈ W
  rw [eqn]
  exact w (Opens.mem_top _)

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
