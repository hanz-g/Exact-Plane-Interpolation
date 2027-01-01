import EPIPaperIScalarReadInfinity

/-! Any nonzero old coordinate away from the origin has a unit denominator and hence actual integral affine coordinates. -/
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
open scoped LaurentSeries
variable {F : Type*} [Field F] [Algebra (LaurentSeries F) K]
variable {R : Type*} [CommRing R] {δ : Fin 6 → PowerSeries F}
  {b : RawContacts δ R} (ruling : OldRuling b)
variable {Z U V : PowerSeries F} {z : F}
local notation "β" => genericScalars F K

theorem read_finite (l : IsUnit (δ 5)) (a : z ≠ 0) (d : z ≠ ruling.origin)
    (h : raw δ Z U V = 0) (k : ruling.Specializes z Z U V) :
    IsUnit Z ∧ ∃ x y : K, MarkValues (some (x,y)) (β Z) (β U) (β V) ∧
      ruling.Section z x y := by
  have e : IsUnit Z := PowerSeries.isUnit_iff_constantCoeff.mpr
    (isUnit_iff_ne_zero.mpr (fun t => d (ruling.infinity_test l a h k t).2.2))
  have nz : β Z ≠ 0 := (e.map β).ne_zero
  exact ⟨e,β U / β Z,β V / β Z,
    ⟨nz,(div_mul_cancel₀ _ nz).symm,(div_mul_cancel₀ _ nz).symm⟩,Z,U,V,e.ne_zero,h,
    (div_mul_cancel₀ _ nz).symm,(div_mul_cancel₀ _ nz).symm,k⟩

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
