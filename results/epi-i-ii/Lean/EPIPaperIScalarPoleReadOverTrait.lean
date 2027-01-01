import EPIPaperIScalarPoleReadAtInfinity

/-! If the marked section is the pole at the generic point, two coordinates already vanish over the entire trait. -/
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
variable (π : Y ⟶ Spec (.of R)) {W : Y.Opens} {A : Y.Modules}
variable [IsSeparated (X ↘ Spec (.of K))]
local notation "o" => (p.x ≫ q) (IsLocalRing.closedPoint K)
local notation "v₀" => poleNet M₀ z a d



include eqn in
theorem OnTrait.at_infinity (B : OnTrait Q (M₀.objTensorPow 3).obj)
    (inj : Function.Injective β)
    (hz : o ∉ M₀.obj.nonvanishingLocus z)
    (ha : o ∈ (M₀.objTensorPow 2).obj.nonvanishingLocus a)
    (hd : o ∈ (M₀.objTensorPow 3).obj.nonvanishingLocus d) :
    B.read (v₀ 0) = 0 ∧ B.read (v₀ 1) = 0 := by
  have t := section_chart (R:=R) q β Q p eqn B.full
  have c := pole_read_infinity q M₀ z a d p t B.frame hz ha hd
  rw [trace_base q β Q p eqn B.full t,trace_base q β Q p eqn B.full t] at c
  exact ⟨inj (c.1.trans (map_zero β).symm),inj (c.2.trans (map_zero β).symm)⟩

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
