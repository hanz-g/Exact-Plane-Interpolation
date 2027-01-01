import EPIPaperIScalarLineDegrees
import EPIEllipticScalarCounts

/-! The balanced scalar jet map is square for every elliptic curve, including the middle unpaired row when m is even. -/
namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf LineBundleClass)
open scoped AlgebraicGeometry
universe u
variable {X : Scheme.{u}} {V W T D : X.Modules} {U O : X.Opens} {m : ℕ}
variable {M L P : InvertibleSheaf X}

open CurveEuler (HasGenus)
variable {K : Type u} [Field K] [X.Over (Spec (.of K))]
attribute [local instance] openAlgebra
variable [IsIntegral X] [IsProper (X ↘ Spec (.of K))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]
    {s : Copies.SpecOf K ⟶ X}
    (b : s ≫ X ↘ Spec (.of K) = 𝟙 _) (h : HasGenus (X ↘ Spec (.of K)) 1)
    {x : ℤ} (hP : P.eulerDegree K = 1) (hM : M.eulerDegree K = 1) (hL : L.eulerDegree K = -x)
    (e : 0 < (m:ℤ)-x)
open Module


open EPI.Elliptic EPI.Elliptic.Scalar
variable {l : ℕ → ℤ}

theorem balanced_pos (v : Balanced m ((m:ℤ)-2*x) l) : 0 < (m:ℤ)-x := by
  have := v.positive 0 (by omega)
  have := v.positive (m-0) (by omega)
  have := v.comp 0 (by omega)
  omega

include b h hP hM hL in
theorem square_bijective (v : Balanced m ((m:ℤ)-2*x) l)
    {G : scalarSections P M L m →ₗ[K] (EPI.Elliptic.Index m (lengths m (weights m l)) → K)}
    (a : Function.Injective G) : Function.Bijective G := by
  have := Module.Finite.of_injective _ a
  refine ⟨a,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp a⟩
  rw [finrank_pi]
  apply Nat.cast_injective (R:=ℤ)
  rw [all_scalar_rank b h hP hM hL (balanced_pos v),
    index_card (show ∀ i ≤ m, 0 ≤ lengths m (weights m l) i from fun _ _ => Int.natCast_nonneg _)]
  exact (square_count v).symm

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
