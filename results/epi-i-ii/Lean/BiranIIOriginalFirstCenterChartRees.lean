import BiranIIOriginalFiniteSurfaceCenterOnOwnChart
import Mathlib.RingTheory.ReesAlgebra
import TauCeti.RingTheory.ReesAlgebra.Grading
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic

/-! The original unweighted finite center, on the actual affine parameter
chart, has the literal coefficient Rees subalgebra of the marked ideal.
The standard τ chart reads the true local projection to the same product.
This does not construct or compare the global blowup. -/
namespace BiranII.OriginalFirstCenterChartRees
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSurfaceAffineLabel BiranII.OriginalSurfaceAffineZeroMark
open BiranII.OriginalFiniteSurfaceCenterOnOwnChart
set_option autoImplicit false
noncomputable section
universe u w

variable {k A : Type u} [Field k] [CommRing A] [Algebra k A] {Y : Scheme.{u}}
variable (v : Spec (CommRingCat.of A) ⟶ Y)
variable (π : Y ⟶ Spec (CommRingCat.of k))
variable (hv : v ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k A)))

variable (I : (pullback π (originalParameterProjection k)).IdealSheafData)

def originalFirstCenterChartIdeal : Ideal (Polynomial A) :=
  ((Scheme.IdealSheafData.equivOfIsAffine (X := Spec (CommRingCat.of (Polynomial A))))
    (I.comap (originalSurfaceAffineParameterMap (v := v) (π := π) (hv := hv)))).map
      (Scheme.ΓSpecIso (CommRingCat.of (Polynomial A))).hom.hom

variable {ι : Type w} (p : ι → (Spec (CommRingCat.of k) ⟶ Y))
variable (hbase : ∀ l, p l ≫ π = 𝟙 (Spec (CommRingCat.of k)))
variable (i : ι)

theorem actual_first_center_chart_ideal_readback
    [IsOpenImmersion v] [Finite ι]
    (avoid : ∀ l, l ≠ i → Disjoint (Set.range v) (Set.range (p l)))
    (hI : I = ⨅ l, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) l).ker)
    (hp : Set.range (p i) ⊆ Set.range v) :
    originalFirstCenterChartIdeal (v := v) (π := π) (hv := hv) (I := I) =
    (RingHom.ker (originalSurfaceAffinePointCoeff
        (v := v) (p := p i) (π := π) (hp := hp) (hv := hv) (hpk := hbase i)).toRingHom).map
      Polynomial.C ⊔ Ideal.span ({Polynomial.X} : Set (Polynomial A)) := by
  let W := Spec (CommRingCat.of (Polynomial A))
  let E := (Scheme.ΓSpecIso (CommRingCat.of (Polynomial A))).commRingCatIsoToRingEquiv
  let g := Scheme.IdealSheafData.equivOfIsAffine (X := W)
  let J : Ideal (Polynomial A) :=
    (RingHom.ker (originalSurfaceAffinePointCoeff
        (v := v) (p := p i) (π := π) (hp := hp) (hv := hv) (hpk := hbase i)).toRingHom).map
      Polynomial.C ⊔ Ideal.span ({Polynomial.X} : Set (Polynomial A))
  let w := originalSurfaceAffineParameterMap (v := v) (π := π) (hv := hv)
  have h : I.comap w = Scheme.IdealSheafData.ofIdealTop (J.map E.symm.toRingHom) :=
    actual_original_finite_center_on_own_chart_polynomial (v := v) (π := π) (hv := hv) (p := p) (hbase := hbase) (i := i)
      (I := I) (avoid := avoid) (hI := hI) (hp := hp)
  have hΓ : g (I.comap w) = J.map E.symm.toRingHom :=
    (congrArg (fun L : W.IdealSheafData => g L) h).trans (g.apply_symm_apply _)
  have hE : E.toRingHom.comp E.symm.toRingHom = RingHom.id (Polynomial A) :=
    RingHom.ext E.apply_symm_apply
  change (g (I.comap w)).map E.toRingHom = J
  exact (congrArg (Ideal.map E.toRingHom) hΓ).trans (by
    rw [Ideal.map_map, hE, Ideal.map_id])

theorem actual_first_center_chart_rees_comparison
    [IsOpenImmersion v] [Finite ι]
    (avoid : ∀ l, l ≠ i → Disjoint (Set.range v) (Set.range (p l)))
    (hI : I = ⨅ l, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) l).ker)
    (hp : Set.range (p i) ⊆ Set.range v) :
    reesAlgebra (originalFirstCenterChartIdeal (v := v) (π := π) (hv := hv) (I := I)) =
      reesAlgebra ((RingHom.ker (originalSurfaceAffinePointCoeff
        (v := v) (p := p i) (π := π) (hp := hp) (hv := hv) (hpk := hbase i)).toRingHom).map
      Polynomial.C ⊔ Ideal.span ({Polynomial.X} : Set (Polynomial A))) :=
  congrArg (fun J : Ideal (Polynomial A) => reesAlgebra J)
    (actual_first_center_chart_ideal_readback (v := v) (π := π) (hv := hv) (p := p) (hbase := hbase) (i := i)
      (I := I) (avoid := avoid) (hI := hI) (hp := hp))

theorem actual_first_center_chart_tau_mem
    [IsOpenImmersion v] [Finite ι]
    (avoid : ∀ l, l ≠ i → Disjoint (Set.range v) (Set.range (p l)))
    (hI : I = ⨅ l, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) l).ker)
    (hp : Set.range (p i) ⊆ Set.range v) :
    (Polynomial.X : Polynomial A) ∈ originalFirstCenterChartIdeal (v := v) (π := π) (hv := hv) (I := I) := by
  rw [actual_first_center_chart_ideal_readback (v := v) (π := π) (hv := hv) (p := p) (hbase := hbase) (i := i)
      (I := I) (avoid := avoid) (hI := hI) (hp := hp)]
  exact (show Ideal.span ({Polynomial.X} : Set (Polynomial A)) ≤ _ from le_sup_right)
    (Ideal.subset_span (by simp))

theorem actual_first_center_rees_tau_and_projection
    [IsOpenImmersion v] [Finite ι]
    (avoid : ∀ l, l ≠ i → Disjoint (Set.range v) (Set.range (p l)))
    (hI : I = ⨅ l, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) l).ker)
    (hp : Set.range (p i) ⊆ Set.range v) :
    let J := originalFirstCenterChartIdeal (v := v) (π := π) (hv := hv) (I := I)
    let hτ := actual_first_center_chart_tau_mem (v := v) (π := π) (hv := hv) (p := p) (hbase := hbase) (i := i)
      (I := I) (avoid := avoid) (hI := hI) (hp := hp)
    let G := reesAlgebra.grade J
    let τT := reesAlgebra.monomialDegreeOne hτ
    (τT : Polynomial (Polynomial A)) = Polynomial.monomial 1 (Polynomial.X : Polynomial A) ∧
    (Proj.awayι G τT (reesAlgebra.monomialDegreeOne_mem_grade hτ) (by decide : 0 < (1 : ℕ)) ≫
      Proj.toSpecCoeff (R := Polynomial A) G) ≫
        (originalSurfaceAffineParameterMap (v := v) (π := π) (hv := hv)) =
      Spec.map (CommRingCat.ofHom (algebraMap (Polynomial A)
        (HomogeneousLocalization.Away G τT))) ≫
        (originalSurfaceAffineParameterMap (v := v) (π := π) (hv := hv)) := by
  intro J hτ G τT
  refine ⟨reesAlgebra.coe_monomialDegreeOne hτ, ?_⟩
  exact congrArg (fun f => f ≫ (originalSurfaceAffineParameterMap (v := v) (π := π) (hv := hv)))
    (Proj.awayι_toSpecCoeff (R := Polynomial A) G
      (reesAlgebra.monomialDegreeOne_mem_grade hτ) (by decide : 0 < (1 : ℕ)))

end
end BiranII.OriginalFirstCenterChartRees
