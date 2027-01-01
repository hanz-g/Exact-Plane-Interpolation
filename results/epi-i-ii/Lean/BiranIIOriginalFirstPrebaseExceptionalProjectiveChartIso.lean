import BiranIIOriginalFirstPrebaseNativeExceptionalCoordinateCompare
import BiranIIOriginalFirstPrebaseThreeChartCover
import BiranIINativeReesProjectiveAwayReadback
import BiranIINativeReesCoordinateTensorNormalized
import BiranIIProjectiveChartBijectiveOfClosedCoordinates

/-! The actual quotient of an original native Rees chart is isomorphic
to the corresponding literal polynomial projective target chart, for
the very ring map induced by the original homogeneous arrow. -/
namespace BiranII.OriginalFirstPrebaseExceptionalProjectiveChartIso
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalSurfaceAffineParameterOpen
open BiranII.OriginalFiniteSurfaceCenterOnOwnChart
open BiranII.OriginalFirstCenterChartRees BiranII.OriginalFirstCenterAffineRange
open BiranII.OriginalAbsoluteFirstCenterCover BiranII.OriginalFirstCenterRelativeIndex
open BiranII.OriginalFirstCenterRelativeMixedSquare BiranII.OriginalFirstCenterRelativeGlued
open BiranII.OriginalFirstGluedRelativeGraphSection BiranII.OriginalFirstGluedStandardReesChart
open BiranII.OriginalPointedCoordinateGraph reesAlgebra
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w

variable {k : Type u} [Field k] {Y : Scheme.{u}}
variable (π : Y ⟶ Spec (CommRingCat.of k))
variable {ι : Type w} [Finite ι]
variable (p : ι → (Spec (CommRingCat.of k) ⟶ Y))
variable (hbase : ∀ i, p i ≫ π = 𝟙 (Spec (CommRingCat.of k)))
variable (A : ι → Type u) [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)]
variable (v : ∀ i, Spec (CommRingCat.of (A i)) ⟶ Y) [∀ i, IsOpenImmersion (v i)]
variable (hv : ∀ i, v i ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k (A i))))
variable (I : (pullback π (originalParameterProjection k)).IdealSheafData)

local notation "Jb" i:arg => (originalFirstCenterChartIdeal
  (v := v i) (π := π) (hv := hv i) (I := I))

variable (hI : I = ⨅ i, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker)
variable (avoid : ∀ i l, l ≠ i → Disjoint (Set.range (v i)) (Set.range (p l)))
variable (owns : ∀ i, Set.range (p i) ⊆ Set.range (v i))

local notation "Gri" i:arg => (grade (Jb i))
local notation "Hi" i:arg h:arg => (HomogeneousLocalization.Away (Gri i) (reesAlgebra.monomialDegreeOne h))


open BiranII.OriginalFirstPrebaseSurfaceZeroSection



open BiranII.OriginalSurfaceAffineLabel BiranII.OriginalAbsoluteAffineTauCenter
open BiranII.OriginalFirstPrebaseSelectedAxisMembership BiranII.OriginalFirstPrebaseAxesExceptionalIdeal

local notation "ρi" i:arg => (originalSurfaceAffinePointCoeff
  (v := v i) (p := p i) (π := π) (hp := owns i) (hv := hv i) (hpk := hbase i))


open BiranII.OriginalFirstPrebaseAbsoluteZeroSurfaceCartesian




open BiranII.OriginalFirstPrebaseCoordinateCoeff BiranII.OriginalFirstPrebaseCoordinateCenter



open BiranII.OriginalFirstPrebaseNativeExceptionalFullIdeal
open BiranII.OriginalFirstPrebaseCoordinateResidue
open BiranII.OriginalFirstFixedTensorCoordinateBundle
open BiranII.OriginalFirstPrebaseNativeExceptionalCoordinateCompare
open BiranII.NativeReesProjectiveAwayReadback BiranII.NativeReesCoordinateTensorNormalized
open BiranII.ProjectiveChartBijectiveOfClosedCoordinates BiranII.OriginalFirstNativeReesOverlapRatios
open HomogeneousLocalization
attribute [local instance] MvPolynomial.gradedAlgebra


theorem actual_original_first_prebase_exceptional_projective_chart_bijective
    (i : ι) (coord : MvPolynomial (Fin 2) k →ₐ[k] A i)
    (hKer : RingHom.ker (AlgHom.toRingHom (ρi i)) =
      Ideal.span (Set.range fun a : Fin 2 => coord (MvPolynomial.X a))) (a : Option (Fin 2)) :
    let P := MvPolynomial (Option (Fin 2)) k
    let S := Polynomial (A i)
    let F : P →+* S := originalFirstPrebaseCoordinateCoeff coord
    let x : Option (Fin 2) → S := fun b => F (MvPolynomial.X b)
    let hSpan : Ideal.span (Set.range x) = Jb i := BiranII.OriginalFirstPrebaseThreeChartCover.actual_original_first_prebase_three_generators
      (π := π) (p := p) (hbase := hbase) (i := i) (v := v i) (hv := hv i) (I := I)
      (hI := hI) (avoid := avoid i) (hp := owns i) coord hKer
    let hX : ∀ b, x b ∈ Jb i := fun b => hSpan ▸ Ideal.subset_span ⟨b, rfl⟩
    let H := Hi i (hX a)
    let c : S →+* H := algebraMap S H
    let Jex : Ideal H := Ideal.map c (Jb i)
    let sub : P →+* P :=
      (TauCeti.coordinateBlowupSubst (R := k) (Set.univ : Set (Option (Fin 2))) a).toRingHom
    ∀ _d : FixedTensorCoordinateChart F c sub,
      Function.Bijective
        ((Ideal.Quotient.mk Jex).comp
          (nativeReesProjectiveAwayMap (algebraMap k S) (Jb i) x hX a)) := by
  intro P S F x hSpan hX H c Jex sub d
  let B : Ideal P := Ideal.span ({MvPolynomial.X a} : Set P)
  let q : H →+* H ⧸ Jex := Ideal.Quotient.mk Jex
  let χ : P →+* H ⧸ Jex := q.comp d.η
  let ψ := q.comp (nativeReesProjectiveAwayMap (algebraMap k S) (Jb i) x hX a)
  obtain ⟨_, _, e, he, _⟩ := actual_original_first_prebase_native_exceptional_coordinate_compare
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) i coord hKer a d
  have hOver : e.hom ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk B)) =
      Spec.map (CommRingCat.ofHom χ) :=
    he.trans ((Spec.map_comp (CommRingCat.ofHom d.η) (CommRingCat.ofHom q)).symm.trans
      (congrArg Spec.map (CommRingCat.ofHom_comp d.η q).symm))
  obtain ⟨hSurj, hKerχ⟩ := labelled_quotient_map_bijective_over_ambient a χ e hOver
  refine projective_chart_bijective_of_closed_coordinates a χ hSurj hKerχ ψ ?_ ?_
  · intro r
    change q (nativeReesProjectiveAwayMap (algebraMap k S) (Jb i) x hX a
      (algebraMap k (Away (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k)
        (MvPolynomial.X a)) r)) = q (d.η (MvPolynomial.C r))
    rw [native_rees_projective_away_map_scalar]
    have hF : F (MvPolynomial.C r) = algebraMap k S r := by
      change Polynomial.map (AlgHom.toRingHom coord)
        (MvPolynomial.optionEquivLeft k (Fin 2) (MvPolynomial.C r)) =
        Polynomial.C (algebraMap k (A i) r)
      rw [MvPolynomial.optionEquivLeft_C, Polynomial.map_C]
      exact congrArg (fun y : A i => Polynomial.C y) (AlgHom.commutes coord r)
    have hη := native_rees_tensor_coordinate_scalar F (Jb i) hX a d r
    rw [hF] at hη
    exact congrArg q hη.symm
  · intro b
    change q (nativeReesProjectiveAwayMap (algebraMap k S) (Jb i) x hX a
      (TauCeti.MvPolynomial.awayXRatio a b.val)) = q (d.η (MvPolynomial.X b.val))
    rw [native_rees_projective_away_map_ratio]
    exact congrArg q (native_rees_tensor_coordinate_ratio F (Jb i) hX a d b.val b.property).symm

end
end BiranII.OriginalFirstPrebaseExceptionalProjectiveChartIso
