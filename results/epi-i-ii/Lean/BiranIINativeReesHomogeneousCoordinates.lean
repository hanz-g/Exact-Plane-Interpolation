import TauCeti.RingTheory.ReesAlgebra.Grading
import TauCeti.RingTheory.MvPolynomial.HomogeneousLocalization
import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor

/-! The canonical homogeneous map on the original marked Rees algebra.
The degree-one coordinates are the native Rees generators themselves.
Functoriality gives every overlap at once without a fake projective model. -/
namespace BiranII.NativeReesHomogeneousCoordinates
open AlgebraicGeometry CategoryTheory
open MvPolynomial HomogeneousLocalization reesAlgebra
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u v

attribute [local instance] MvPolynomial.gradedAlgebra

variable {σ : Type v} {k S : Type (max u v)} [CommRing k] [CommRing S]
variable (c : k →+* S) (J : Ideal S) (x : σ → S) (hx : ∀ a, x a ∈ J)

local notation "P" => (MvPolynomial σ k)
local notation "G" => (MvPolynomial.homogeneousSubmodule σ k)
local notation "T" => (reesAlgebra.grade J)
local notation "m" a:arg => (reesAlgebra.monomialDegreeOne (hx a))

def nativeReesHomogeneousCoordinates : G →+*ᵍ T where
  toRingHom := MvPolynomial.eval₂Hom ((algebraMap S (reesAlgebra J)).comp c)
    (fun a => m a)
  map_mem := by
    intro n f hf
    have h := ((mem_homogeneousSubmodule _ _).mp hf).isWeightedHomogeneous_const (1 : ℕ)
    have hh : f.IsWeightedHomogeneous (fun _ : σ => (1 : ℕ)) n := by
      simpa only [nsmul_eq_mul, mul_one, Nat.cast_id] using h
    exact hh.eval₂_mem
      (fun r => SetLike.algebraMap_mem_graded T (c r))
      (fun a => reesAlgebra.monomialDegreeOne_mem_grade (hx a))

theorem native_rees_homogeneous_coordinates_X (a : σ) :
    nativeReesHomogeneousCoordinates c J x hx (MvPolynomial.X a) = m a :=
  MvPolynomial.eval₂Hom_X' _ _ _

theorem native_rees_homogeneous_coordinates_C (r : k) :
    nativeReesHomogeneousCoordinates c J x hx (MvPolynomial.C r) =
      algebraMap S (reesAlgebra J) (c r) :=
  MvPolynomial.eval₂Hom_C _ _ _

theorem native_rees_homogeneous_coordinates_irrelevant (hJ : Ideal.span (Set.range x) = J) :
    HomogeneousIdeal.irrelevant T ≤
      (HomogeneousIdeal.irrelevant G).map (nativeReesHomogeneousCoordinates c J x hx) := by
  change (HomogeneousIdeal.irrelevant T).toIdeal ≤
    Ideal.map (nativeReesHomogeneousCoordinates c J x hx).toRingHom (HomogeneousIdeal.irrelevant G).toIdeal
  rw [reesAlgebra.irrelevant_eq_span_monomialDegreeOne hJ]
  apply Ideal.span_le.mpr
  rintro _ ⟨a, rfl⟩
  have ha : (MvPolynomial.X a : P) ∈ (HomogeneousIdeal.irrelevant G).toIdeal :=
    HomogeneousIdeal.mem_irrelevant_of_mem G (by decide : 0 < (1 : ℕ))
      ((mem_homogeneousSubmodule _ _).mpr (isHomogeneous_X k a))
  have hb := Ideal.mem_map_of_mem (nativeReesHomogeneousCoordinates c J x hx).toRingHom ha
  change nativeReesHomogeneousCoordinates c J x hx (MvPolynomial.X a) ∈ _ at hb
  rw [native_rees_homogeneous_coordinates_X] at hb
  exact hb

def nativeReesProjectiveCoordinates (hJ : Ideal.span (Set.range x) = J) :
    Proj T ⟶ Proj G :=
  Proj.map (nativeReesHomogeneousCoordinates c J x hx)
    (native_rees_homogeneous_coordinates_irrelevant c J x hx hJ)

theorem native_rees_projective_coordinates_preimage
    (hJ : Ideal.span (Set.range x) = J) (a : σ) :
    (nativeReesProjectiveCoordinates c J x hx hJ) ⁻¹ᵁ
      (Proj.basicOpen G (MvPolynomial.X a)) = Proj.basicOpen T (m a) := by
  rw [nativeReesProjectiveCoordinates, Proj.map_preimage_basicOpen, native_rees_homogeneous_coordinates_X]

end
end BiranII.NativeReesHomogeneousCoordinates
