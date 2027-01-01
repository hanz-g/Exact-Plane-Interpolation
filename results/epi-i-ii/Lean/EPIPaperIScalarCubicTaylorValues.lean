import EPIPaperIScalarOneFibrePerMark

/-! The same three global sections give the Taylor rows after scalar extension. The projective cubic relation and the marked affine ratios commute with this extension. -/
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
variable (v : Module.Basis (Fin 3) K Γ((powerLine M 3).obj,⊤)) {δ : Fin 6 → K}
local notation "ι" => algebraMap K S
local notation "res" => PowerSeries.constantCoeff

def LineAtlas.cubicTaylor (S : Type*) [Field S] [Algebra K S] (i : Fin 3) :=
  PowerSeries.map (algebraMap K S) (c.originRead (v i))

theorem LineAtlas.cubic_read (S : Type*) [Field S] [Algebra K S] (z : Γ((powerLine M 3).obj,⊤)) :
    PowerSeries.map (algebraMap K S) (c.originRead z) =
      (algebraMap K S (v.repr z 0)) • c.cubicTaylor v S 0 +
      (algebraMap K S (v.repr z 1)) • c.cubicTaylor v S 1 +
      (algebraMap K S (v.repr z 2)) • c.cubicTaylor v S 2 := by
  rw [cubic_basis_expand v c.originRead z]
  simp only [cubicTaylor,map_add,Algebra.smul_def,
    PowerSeries.algebraMap_eq,map_mul,PowerSeries.map_C]

theorem LineAtlas.cubic_equation (S : Type*) [Field S] [Algebra K S]
    (h : raw (PowerSeries.C ∘ δ) (c.originRead (v 0)) (c.originRead (v 1))
      (c.originRead (v 2)) = 0) :
    raw (PowerSeries.C ∘ (algebraMap K S) ∘ δ) (c.cubicTaylor v S 0)
      (c.cubicTaylor v S 1) (c.cubicTaylor v S 2) = 0 := by
  have h' := congrArg (PowerSeries.map (algebraMap K S)) h
  simpa only [MarkedCubic.raw,cubicTaylor,map_zero,map_add,map_mul,map_sub,map_pow,
    Function.comp_apply,PowerSeries.map_C] using h'

theorem LineAtlas.cubic_residue (i : Fin 3) (a : S)
    (h : ι (res (c.originRead (v i))) = a * ι (res (c.originRead (v 0)))) :
    res (c.cubicTaylor v S i) = a * res (c.cubicTaylor v S 0) := by
  simpa only [cubicTaylor,PowerSeries.constantCoeff_map] using h

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
