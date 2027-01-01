import BiranIIOriginalFirstFixedTensorCoordinateScheme
import BiranIIOriginalFirstNativeReesOverlapRatios
import Mathlib.RingTheory.MvPolynomial.Ideal
import TauCeti.RingTheory.Ideal.AffineBlowup.Coordinates
import TauCeti.RingTheory.ReesAlgebra.AffineBlowup

/-! The two true standard charts of the translated horizontal center, along the
actual flat coefficient map after the cut. This compares its native Rees ring,
not the divisor quotient of the first blowup. -/
namespace BiranII.SecondGraphNativeAxisTensor
open AlgebraicGeometry CategoryTheory HomogeneousLocalization reesAlgebra
open BiranII.OriginalFirstFixedTensorCoordinateScheme BiranII.OriginalFirstNativeReesOverlapRatios
open scoped TensorProduct AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

abbrev Plane (K : Type u) [CommRing K] := MvPolynomial (Fin 2) K
abbrev Xaxis (K : Type u) [CommRing K] (i : Fin 2) : Plane K := MvPolynomial.X i
abbrev center (K : Type u) [CommRing K] : Ideal (Plane K) :=
  Ideal.span ((MvPolynomial.X : Fin 2 → Plane K) '' (Set.univ : Set (Fin 2)))

theorem center_eq_idealOfVars (K : Type u) [CommRing K] :
    center K = MvPolynomial.idealOfVars (Fin 2) K := by
  change Ideal.span ((MvPolynomial.X : Fin 2 → Plane K) '' Set.univ) =
    Ideal.span (Set.range (MvPolynomial.X : Fin 2 → Plane K))
  rw [Set.image_univ]

abbrev modelChart (K : Type u) [CommRing K] (i : Fin 2) :=
  (center K).affineBlowup (Xaxis K i) (Localization.Away (Xaxis K i))

variable {K S : Type u} [CommRing K] [CommRing S] [Algebra (Plane K) S]
variable [Module.Flat (Plane K) S]

def nativeAxisTensorIso (J : Ideal S) (p : Fin 2)
    (hJ : (center K).map (algebraMap (Plane K) S) = J)
    (hp : algebraMap (Plane K) S (Xaxis K p) ∈ J) :
    (S ⊗[Plane K] modelChart K p) ≃ₐ[S] Away (grade J) (monomialDegreeOne hp) := by
  subst J
  let x := Xaxis K p
  let y := algebraMap (Plane K) S x
  let L := Localization.Away x
  let T := Localization.Away y
  let _ : IsScalarTower (Plane K) S T :=
    inferInstanceAs (IsScalarTower (Plane K) S (Localization.Away y))
  let _ : IsLocalization.Away (algebraMap (Plane K) S x) T :=
    inferInstanceAs (IsLocalization.Away y (Localization.Away y))
  let e := Ideal.affineBlowupTensorEquiv (A := S) (S := L) (T := T) (center K) x
    (Ideal.isLeftRegular_algebraMap_tensorProduct_affineBlowup
      (A := S) (S := L) (center K) x)
  exact e.trans (reesAlgebra.awayEquivAffineBlowup T hp).symm

def polynomialAxisModelEquiv (K : Type u) [CommRing K] (p : Fin 2) :
    Plane K ≃+* modelChart K p :=
  (TauCeti.coordinateBlowupEquiv (R := K) (Set.univ : Set (Fin 2)) p
    (Localization.Away (Xaxis K p))).toRingEquiv

def polynomialAxisSubstitution (K : Type u) [CommRing K] (p : Fin 2) :
    Plane K →+* Plane K :=
  (TauCeti.coordinateBlowupSubst (R := K) (Set.univ : Set (Fin 2)) p).toRingHom

theorem polynomial_axis_model_structure (K : Type u) [CommRing K] (p : Fin 2) :
    (polynomialAxisModelEquiv K p).toRingHom.comp (polynomialAxisSubstitution K p) =
      algebraMap (Plane K) (modelChart K p) := by
  apply RingHom.ext
  intro a
  exact TauCeti.coordinateBlowupEquiv_subst (R := K) (Set.univ : Set (Fin 2)) p
    (Localization.Away (Xaxis K p)) a

abbrev nativeAxisCoeff (J : Ideal S) (p : Fin 2)
    (hp : algebraMap (Plane K) S (Xaxis K p) ∈ J) :
    S →+* Away (grade J) (monomialDegreeOne hp) :=
  algebraMap S _

def nativeAxisTensorRingHom (J : Ideal S) (p : Fin 2)
    (hJ : (center K).map (algebraMap (Plane K) S) = J)
    (hp : algebraMap (Plane K) S (Xaxis K p) ∈ J) :
    Plane K →+* Away (grade J) (monomialDegreeOne hp) :=
  fixedTensorCoordinateRingHom (P := Plane K) (S := S) (B := modelChart K p)
    (H := Away (grade J) (monomialDegreeOne hp))
    (nativeAxisTensorIso J p hJ hp) (polynomialAxisModelEquiv K p)

end
end BiranII.SecondGraphNativeAxisTensor
