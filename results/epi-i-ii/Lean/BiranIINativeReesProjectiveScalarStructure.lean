import BiranIINativeReesHomogeneousCoordinates
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic

/-! Literal same-coefficient arrow for the canonical native Proj.map. -/
namespace BiranII.NativeReesProjectiveScalarStructure
open BiranII.NativeReesHomogeneousCoordinates
open AlgebraicGeometry CategoryTheory
open MvPolynomial HomogeneousLocalization reesAlgebra
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u v w

attribute [local instance] MvPolynomial.gradedAlgebra

variable {σ : Type v} {k S : Type (max u v)} [CommRing k] [CommRing S]
variable (c : k →+* S) (J : Ideal S) (x : σ → S) (hx : ∀ a, x a ∈ J)

local notation "P" => (MvPolynomial σ k)
local notation "G" => (MvPolynomial.homogeneousSubmodule σ k)
local notation "T" => (reesAlgebra.grade J)



private theorem native_rees_degree_zero_scalar :
    (nativeReesHomogeneousCoordinates c J x hx).gradedZeroRingHom.comp (algebraMap k (G 0)) =
      (algebraMap S (T 0)).comp c := by
  let g := nativeReesHomogeneousCoordinates c J x hx
  apply RingHom.ext
  intro r
  apply Subtype.ext
  change (g.gradedZeroRingHom (algebraMap k (G 0) r) : reesAlgebra J) =
    ((algebraMap S (T 0) (c r)) : reesAlgebra J)
  change g ((algebraMap k (G 0) r : G 0) : P) = _
  rw [SetLike.GradeZero.coe_algebraMap, SetLike.GradeZero.coe_algebraMap]
  exact native_rees_homogeneous_coordinates_C c J x hx r

private theorem fixed_proj_map_over_coefficient
    {r s p q : Type w} [CommRing r] [CommRing s] [CommRing p] [CommRing q]
    [Algebra r p] [Algebra s q]
    {𝒢 : ℕ → Submodule r p} {𝒯 : ℕ → Submodule s q}
    [GradedAlgebra 𝒢] [GradedAlgebra 𝒯]
    (f : 𝒢 →+*ᵍ 𝒯)
    (hf : HomogeneousIdeal.irrelevant 𝒯 ≤ (HomogeneousIdeal.irrelevant 𝒢).map f)
    (a : r →+* s)
    (ha : f.gradedZeroRingHom.comp (algebraMap r (𝒢 0)) = (algebraMap s (𝒯 0)).comp a) :
    Proj.map f hf ≫ Proj.toSpecCoeff (R := r) 𝒢 =
      Proj.toSpecCoeff (R := s) 𝒯 ≫ Spec.map (CommRingCat.ofHom a) := by
  rw [Proj.toSpecCoeff_def, Proj.toSpecCoeff_def, Proj.map_toSpecZero_assoc,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp, ha, CommRingCat.ofHom_comp, Spec.map_comp]
  exact (Category.assoc _ _ _).symm

theorem native_rees_projective_preserves_original_scalar
    (hJ : Ideal.span (Set.range x) = J) :
    nativeReesProjectiveCoordinates c J x hx hJ ≫ Proj.toSpecCoeff (R := k) G =
      Proj.toSpecCoeff (R := S) T ≫ Spec.map (CommRingCat.ofHom c) := by
  unfold nativeReesProjectiveCoordinates
  exact fixed_proj_map_over_coefficient (𝒢 := G) (𝒯 := T)
    (nativeReesHomogeneousCoordinates c J x hx)
    (native_rees_homogeneous_coordinates_irrelevant c J x hx hJ) c
    (native_rees_degree_zero_scalar c J x hx)

end
end BiranII.NativeReesProjectiveScalarStructure
