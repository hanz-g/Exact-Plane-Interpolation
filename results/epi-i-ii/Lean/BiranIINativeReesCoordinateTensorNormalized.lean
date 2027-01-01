import BiranIIOriginalFirstFixedTensorCoordinateBundle
import BiranIIOriginalFirstNativeReesPivotRegular
import TauCeti.RingTheory.Ideal.AffineBlowup.Coordinates

/-! Read the normalized coordinates of the true tensor chart before the
exceptional quotient, where cancellation of the native pivot is valid. -/
namespace BiranII.NativeReesCoordinateTensorNormalized
open AlgebraicGeometry CategoryTheory
open BiranII.OriginalFirstFixedTensorCoordinateBundle
open BiranII.OriginalFirstNativeReesPivotRegular BiranII.OriginalFirstNativeReesOverlapRatios
open MvPolynomial HomogeneousLocalization reesAlgebra
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u v w

variable {σ : Type v} {k S : Type (max u v)} [CommRing k] [CommRing S]
variable (F : MvPolynomial σ k →+* S) (J : Ideal S)
variable (hx : ∀ a : σ, F (MvPolynomial.X a) ∈ J) (a : σ)

private abbrev nativeCoordinateCoefficient {B : Type w} [CommRing B]
    (K : Ideal B) (x : B) (hx : x ∈ K) :
    B →+* Away (reesAlgebra.grade K) (reesAlgebra.monomialDegreeOne hx) :=
  algebraMap B _

local notation "c" => (nativeCoordinateCoefficient J (F (MvPolynomial.X a)) (hx a))
private abbrev nativeCoordinateSubstitution (k : Type (max u v)) [CommRing k] {σ : Type v} (a : σ) :
    MvPolynomial σ k →+* MvPolynomial σ k :=
  AlgHom.toRingHom (TauCeti.coordinateBlowupSubst (R := k) (Set.univ : Set σ) a)

local notation "sub" => (nativeCoordinateSubstitution k a)

private theorem fixed_tensor_spec_square_ring_comp
    {P₀ S₀ H₀ Q₀ : Type w} [CommRing P₀] [CommRing S₀] [CommRing H₀] [CommRing Q₀]
    (f : P₀ →+* S₀) (g : S₀ →+* H₀) (b : P₀ →+* Q₀) (d : Q₀ →+* H₀)
    (h : Spec.map (CommRingCat.ofHom g) ≫ Spec.map (CommRingCat.ofHom f) =
      Spec.map (CommRingCat.ofHom d) ≫ Spec.map (CommRingCat.ofHom b)) :
    g.comp f = d.comp b := by
  have hCat : CommRingCat.ofHom f ≫ CommRingCat.ofHom g =
      CommRingCat.ofHom b ≫ CommRingCat.ofHom d :=
    Spec.map_injective (by simpa only [Spec.map_comp] using h)
  exact congrArg (fun a : CommRingCat.of P₀ ⟶ CommRingCat.of H₀ => a.hom) hCat

private theorem tensor_coordinate_coeff_comp (d : FixedTensorCoordinateChart F c sub) :
    RingHom.comp c F = d.η.comp sub :=
  fixed_tensor_spec_square_ring_comp F c sub d.η d.cartesian.w

theorem native_rees_tensor_coordinate_ratio (d : FixedTensorCoordinateChart F c sub)
    (b : σ) (hb : b ≠ a) :
    d.η (MvPolynomial.X b) = firstNativeReesRatio J (hx a) (hx b) := by
  have hE := tensor_coordinate_coeff_comp F J hx a d
  have ha : c (F (MvPolynomial.X a)) = d.η (MvPolynomial.X a) := by
    have hd : c (F (MvPolynomial.X a)) = d.η (sub (MvPolynomial.X a)) :=
      DFunLike.congr_fun hE (MvPolynomial.X a)
    rw [show sub (MvPolynomial.X a) = MvPolynomial.X a from
      TauCeti.coordinateBlowupSubst_X_pivot _ a] at hd
    exact hd
  have hu : c (F (MvPolynomial.X b)) = d.η (MvPolynomial.X b * MvPolynomial.X a) := by
    have hd : c (F (MvPolynomial.X b)) = d.η (sub (MvPolynomial.X b)) :=
      DFunLike.congr_fun hE (MvPolynomial.X b)
    rw [show sub (MvPolynomial.X b) = MvPolynomial.X b * MvPolynomial.X a from
      TauCeti.coordinateBlowupSubst_X_of_mem _ a (Set.mem_univ b) hb] at hd
    exact hd
  obtain ⟨hreg, hprod⟩ := actual_first_native_rees_pivot_regular_and_ratio_product J (hx a) (hx b)
  apply hreg
  calc
    c (F (MvPolynomial.X a)) * d.η (MvPolynomial.X b) =
        d.η (MvPolynomial.X b * MvPolynomial.X a) := by
      rw [map_mul, ← ha]
      exact mul_comm (c (F (MvPolynomial.X a))) (d.η (MvPolynomial.X b))
    _ = c (F (MvPolynomial.X b)) := hu.symm
    _ = c (F (MvPolynomial.X a)) * firstNativeReesRatio J (hx a) (hx b) := hprod.symm

theorem native_rees_tensor_coordinate_scalar (d : FixedTensorCoordinateChart F c sub)
    (r : k) :
    d.η (MvPolynomial.C r) = c (F (MvPolynomial.C r)) := by
  have hE := tensor_coordinate_coeff_comp F J hx a d
  have hh : c (F (MvPolynomial.C r)) = d.η (sub (MvPolynomial.C r)) :=
    DFunLike.congr_fun hE (MvPolynomial.C r)
  have hs : sub (MvPolynomial.C r) = MvPolynomial.C r :=
    AlgHom.commutes (TauCeti.coordinateBlowupSubst (R := k) (Set.univ : Set σ) a) r
  rw [hs] at hh
  exact hh.symm

end
end BiranII.NativeReesCoordinateTensorNormalized
