import BiranIINativeFlatOriginIdealExtension
import BiranIIOriginalFirstPrebaseCoordinateCenter
import BiranIIOriginalFirstCenterAffineRange

/-! Original same marked scheme-level specialization of the exact
typed ring-map extension. The native coordinate map and affine range
are not changed. This separates the actual large dependent telescope
from ring-map composition and ideal transport. -/
namespace BiranII.OriginalFirstMarkedFlatReesOriginExtension
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open BiranII.NativeThreeReesLaurentFraction
open BiranII.OriginalFirstPrebaseCoordinateCoeff BiranII.OriginalFirstPrebaseCoordinateCenter
open BiranII.OriginalSurfaceAffineLabel BiranII.OriginalSurfaceAffineZeroMark
open BiranII.OriginalSurfaceAffineParameterOpen BiranII.OriginalFiniteSurfaceCenterOnOwnChart
open BiranII.OriginalFirstCenterChartRees BiranII.OriginalFirstCenterAffineRange
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w

theorem actual_original_first_marked_range_flat_origin_extension
    {k A : Type u} [Field k] [CommRing A] [Algebra k A] {Y : Scheme.{u}}
    (π : Y ⟶ Spec (CommRingCat.of k)) {ι : Type w} [Finite ι]
    (p : ι → (Spec (CommRingCat.of k) ⟶ Y))
    (hbase : ∀ i, p i ≫ π = 𝟙 (Spec (CommRingCat.of k))) (i : ι)
    (v : Spec (CommRingCat.of A) ⟶ Y) [IsOpenImmersion v]
    (hv : v ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k A)))
    (I : (pullback π (originalParameterProjection k)).IdealSheafData)
    (hI : I = ⨅ l, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) l).ker)
    (avoid : ∀ l, l ≠ i → Disjoint (Set.range v) (Set.range (p l)))
    (hp : Set.range (p i) ⊆ Set.range v)
    (coord : MvPolynomial (Fin 2) k →ₐ[k] A)
    (hEt : Etale (Spec.map (CommRingCat.ofHom coord.toRingHom)))
    (hKer : RingHom.ker (originalSurfaceAffinePointCoeff
      (v := v) (p := p i) (π := π) (hp := hp) (hv := hv) (hpk := hbase i)).toRingHom =
        Ideal.span (Set.range fun a : Fin 2 => coord (MvPolynomial.X a)))
    (C : Type u) [CommRing C]
    (r : Γ(pullback π (originalParameterProjection k),
      (originalFirstCenterAffineRange (v := v) (π := π) (hv := hv)).val) →+* C)
    (hr : r.Flat) :
    ∃ f : MvPolynomial (Fin 3) k →+* C, f.Flat ∧
      (Ideal.span (Set.range (MvPolynomial.X : Fin 3 → MvPolynomial (Fin 3) k))).map f =
        (I.ideal (originalFirstCenterAffineRange (v := v) (π := π) (hv := hv))).map r := by
  let U : (pullback π (originalParameterProjection k)).affineOpens :=
    originalFirstCenterAffineRange (v := v) (π := π) (hv := hv)
  let E : Γ(pullback π (originalParameterProjection k),U.val) ≃+* Polynomial A :=
    originalFirstCenterRangeCoefficients (v := v) (π := π) (hv := hv)
  let F : MvPolynomial (Option (Fin 2)) k →+* Polynomial A :=
    originalFirstPrebaseCoordinateCoeff coord
  have hF : F.Flat :=
    (RingHom.Etale.iff_flat_and_formallyUnramified.mp
      (actual_original_first_prebase_coordinate_etale coord hEt)).1
  have hJ₀ : (Ideal.span (MvPolynomial.X '' (Set.univ : Set (Option (Fin 2))))).map F =
      originalFirstCenterChartIdeal (v := v) (π := π) (hv := hv) (I := I) :=
    actual_original_first_prebase_local_center_is_coordinate_extension
      (π := π) (p := p) (hbase := hbase) (i := i) (v := v) (hv := hv) (I := I)
      (hI := hI) (avoid := avoid) (hp := hp) coord hKer
  have hE : (I.ideal U).map E.toRingHom =
      originalFirstCenterChartIdeal (v := v) (π := π) (hv := hv) (I := I) :=
    actual_first_center_range_ideal_readback (v := v) (π := π) (hv := hv) (I := I)
  have hK : (I.ideal U).map E.toRingHom =
      (Ideal.span (MvPolynomial.X '' (Set.univ : Set (Option (Fin 2))))).map F :=
    hE.trans hJ₀.symm
  change ∃ f : base k →+* C, f.Flat ∧ (origin k).map f = (I.ideal U).map r
  exact BiranII.NativeFlatOriginIdealExtension.actual_native_flat_origin_ideal_extension
    k (Polynomial A) Γ(pullback π (originalParameterProjection k),U.val) C
    E F hF (I.ideal U) hK r hr

end
end BiranII.OriginalFirstMarkedFlatReesOriginExtension
