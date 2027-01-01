import BiranIIOriginalLabelledNativePrunedCenter

/-! After the true marked coordinate chart has already been pruned, the
second native comparison may take its denominator to be literally 1.
The center and its coordinate elements remain the original center. -/
namespace BiranII.OriginalPreprunedUnitDenominator
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalSurfaceAffineLabel
open BiranII.OriginalFirstCenterChartRees BiranII.OriginalFiniteSurfaceCenterOnOwnChart
open BiranII.OriginalAbsoluteAffineTauCenter BiranII.OriginalPrunedOriginCoordinateSpan
open BiranII.OriginalPointedOriginQuotient BiranII.OriginalPointedOriginLocalizedKernel
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w

variable {k A : Type u} [Field k] [CommRing A] [Algebra k A] {Y : Scheme.{u}}
variable (v : Spec (CommRingCat.of A) ⟶ Y) [IsOpenImmersion v]
variable (π : Y ⟶ Spec (CommRingCat.of k))
variable (hv : v ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k A)))
variable (I : (pullback π (originalParameterProjection k)).IdealSheafData)
variable {ι : Type w} [Finite ι] (p : ι → (Spec (CommRingCat.of k) ⟶ Y))
variable (hbase : ∀ l, p l ≫ π = 𝟙 (Spec (CommRingCat.of k))) (i : ι)
variable (avoid : ∀ l, l ≠ i → Disjoint (Set.range v) (Set.range (p l)))
variable (hI : I = ⨅ l, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) l).ker)
variable (hp : Set.range (p i) ⊆ Set.range v)
variable (coord : MvPolynomial (Fin 2) k →ₐ[k] A)

local notation "J" => (originalFirstCenterChartIdeal (v := v) (π := π) (hv := hv) (I := I))
local notation "lab" => (originalSurfaceAffinePointCoeff
  (v := v) (p := p i) (π := π) (hp := hp) (hv := hv) (hpk := hbase i))
local notation "D" => (Localization.Away (1 : A))
local notation "coeff" => (algebraMap A D)

include avoid hI in
theorem actual_original_prepruned_unit_denominator_center
    (hKer : RingHom.ker (lab).toRingHom = Ideal.span (Set.range fun j : Fin 2 =>
      coord (MvPolynomial.X j))) :
    let _ : Algebra (MvPolynomial (Fin 2) k) D := (RingHom.comp coeff coord.toRingHom).toAlgebra
    (∀ j : Fin 2, Polynomial.C (coord (MvPolynomial.X j)) ∈ J) ∧
      algebraMap (MvPolynomial (Fin 2) k) D = RingHom.comp coeff coord.toRingHom ∧
      (J).map (Polynomial.mapRingHom coeff) = BiranII.OriginalNativeTauTensorEquiv.nativePrunedTauLocalizedCentre (k := k) (1 : A) := by
  intro inst
  let _ : Algebra (MvPolynomial (Fin 2) k) D := inst
  have hK : RingHom.ker (lab).toRingHom = selectedOriginIdeal coord := hKer
  have hAt (j : Fin 2) : lab (coord (MvPolynomial.X j)) = 0 := by
    have hm : coord (MvPolynomial.X j) ∈ RingHom.ker (lab).toRingHom := by
      rw [hK]
      exact Ideal.subset_span ⟨j,rfl⟩
    exact RingHom.mem_ker.mp hm
  have hd : lab (1 : A) = 1 := map_one _
  have hk : RingHom.ker (selectedPrunedResidue lab (1 : A) hd).toRingHom =
      (selectedOriginIdeal coord).map coeff :=
    pruned_ker_of_annihilated_mod_ideal lab (1 : A) hd (selectedOriginIdeal coord)
      hK.ge (fun x hx => by rw [one_mul, ← hK]; exact hx)
  have hChart := actual_first_center_chart_ideal_readback
    (v := v) (π := π) (hv := hv) (p := p) (hbase := hbase) (i := i)
    (I := I) (avoid := avoid) (hI := hI) (hp := hp)
  refine ⟨?_,rfl,?_⟩
  · intro j
    rw [hChart]
    have hm : Polynomial.C (coord (MvPolynomial.X j)) ∈
        (RingHom.ker (lab).toRingHom).map Polynomial.C :=
      Ideal.mem_map_of_mem Polynomial.C (RingHom.mem_ker.mpr (hAt j))
    exact (show (RingHom.ker (lab).toRingHom).map Polynomial.C ≤
      (RingHom.ker (lab).toRingHom).map Polynomial.C ⊔
        Ideal.span ({Polynomial.X} : Set (Polynomial A)) from le_sup_left) hm
  · exact BiranII.OriginalLabelledNativePrunedCenter.actual_original_labelled_native_pruned_center
      (v := v) (π := π) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (i := i) (avoid := avoid) (hI := hI) (hp := hp) coord (1 : A) hd hk hAt

end
end BiranII.OriginalPreprunedUnitDenominator
