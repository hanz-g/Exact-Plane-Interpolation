import BiranIIOriginalFirstPhysicalRosterEntry

/-! Same native registered graph constructor, arbitrary normalized ratio in the actual parameter ring. The original center image, regular pivot and marked residue are preserved. -/
namespace BiranII.OriginalFirstPhysicalRatioRosterEntryConstructor
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalFirstPhysicalRosterEntry BiranII.OriginalFirstCenterChartRees
open BiranII.OriginalSurfaceAffineLabel BiranII.OriginalSurfaceAffineParameterOpen
open BiranII.OriginalSurfaceAffineZeroMark
open BiranII.OriginalFiniteSurfaceCenterOnOwnChart
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] {Y : Scheme.{u}}
variable (π : Y ⟶ Spec (CommRingCat.of k))
variable {ι : Type w} [Finite ι] (p : ι → (Spec (CommRingCat.of k) ⟶ Y))
variable (hbase : ∀ i, p i ≫ π = 𝟙 (Spec (CommRingCat.of k)))
variable (A : ι → Type u) [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)]
variable (v : ∀ i, Spec (CommRingCat.of (A i)) ⟶ Y) [∀ i, IsOpenImmersion (v i)]
variable (hv : ∀ i, v i ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k (A i))))
variable (I : (pullback π (originalParameterProjection k)).IdealSheafData)
variable (hI : I = ⨅ i, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker)
variable (avoid : ∀ i l, l ≠ i → Disjoint (Set.range (v i)) (Set.range (p l)))
variable (owns : ∀ i, Set.range (p i) ⊆ Set.range (v i))
local notation "Entry" => (OriginalFirstPhysicalRosterEntry (π := π) (A := A) (v := v)
  (hv := hv) (I := I) (p := p) (hbase := hbase) (owns := owns))

include hI avoid in
theorem actual_original_roster_entry_from_common_ratio_graph
    (i : ι) (t : R) (ht : IsLeftRegular t) (r : R →+* k)
    (coord : MvPolynomial (Fin 2) k →ₐ[k] A i)
    (b : A i →ₐ[k] R) (ratio : Fin 2 → R)
    (hKer : RingHom.ker (originalSurfaceAffinePointCoeff
      (v := v i) (p := p i) (π := π) (hp := owns i) (hv := hv i) (hpk := hbase i)).toRingHom =
      Ideal.span (Set.range fun j : Fin 2 => coord (MvPolynomial.X j)))
    (hLabel : r.comp b.toRingHom =
      (originalSurfaceAffinePointCoeff (v := v i) (p := p i) (π := π)
        (hp := owns i) (hv := hv i) (hpk := hbase i)).toRingHom)
    (hAxes : ∀ j : Fin 2, b (coord (MvPolynomial.X j)) = t * ratio j) :
    ∃ M : Entry i t r,
      M.graph = Polynomial.eval₂RingHom b.toRingHom t ∧
      ∀ j : Fin 2, M.graph (Polynomial.C (coord (MvPolynomial.X j))) =
        M.graph Polynomial.X * ratio j := by
  let f := Polynomial.eval₂RingHom b.toRingHom t
  let rho := originalSurfaceAffinePointCoeff (v := v i) (p := p i) (π := π)
    (hp := owns i) (hv := hv i) (hpk := hbase i)
  let J := originalFirstCenterChartIdeal (v := v i) (π := π) (hv := hv i) (I := I)
  let K := RingHom.ker rho.toRingHom
  have hX : f Polynomial.X = t := Polynomial.eval₂_X _ _
  have hC (c : A i) : f (Polynomial.C c) = b c := Polynomial.eval₂_C _ _
  have hCmap : f.comp Polynomial.C = b.toRingHom := RingHom.ext hC
  have hJ : J = K.map Polynomial.C ⊔ Ideal.span ({Polynomial.X} : Set (Polynomial (A i))) :=
    actual_first_center_chart_ideal_readback (v := v i) (π := π) (hv := hv i)
      (p := p) (hbase := hbase) (i := i) (I := I) (avoid := avoid i) (hI := hI) (hp := owns i)
  have hAxis (j : Fin 2) : f (Polynomial.C (coord (MvPolynomial.X j))) =
      t * ratio j := (hC _).trans (hAxes j)
  have hK : K = Ideal.span (Set.range fun j : Fin 2 => coord (MvPolynomial.X j)) := hKer
  have hLower : K.map (f.comp Polynomial.C) ≤ Ideal.span ({t} : Set R) := by
    rw [hK,Ideal.map_span]
    apply Ideal.span_le.mpr
    rintro _ ⟨x,⟨j,rfl⟩,rfl⟩
    change f (Polynomial.C (coord (MvPolynomial.X j))) ∈ _
    rw [hAxis]
    exact (Ideal.span ({t} : Set R)).mul_mem_right _ (Ideal.subset_span (by simp))
  have hXmap : (Ideal.span ({Polynomial.X} : Set (Polynomial (A i)))).map f =
      Ideal.span ({t} : Set R) := by
    rw [Ideal.map_span,Set.image_singleton,hX]
  have hMap : J.map f = Ideal.span ({f Polynomial.X} : Set R) := by
    calc
      _ = (K.map Polynomial.C ⊔ Ideal.span ({Polynomial.X} : Set (Polynomial (A i)))).map f :=
        congrArg (Ideal.map f) hJ
      _ = K.map (f.comp Polynomial.C) ⊔ Ideal.span ({t} : Set R) := by
        rw [Ideal.map_sup,Ideal.map_map,hXmap]
      _ = Ideal.span ({t} : Set R) := sup_eq_right.mpr hLower
      _ = _ := by rw [hX]
  let M : Entry i t r :=
    { graph := f
      centerImage := hMap
      regular := hX.symm ▸ ht
      parameter := hX
      scalars := fun z => (hC _).trans (b.commutes z)
      labelReadback := by rw [hCmap]; exact hLabel }
  refine ⟨M,rfl,?_⟩
  intro j
  change f (Polynomial.C (coord (MvPolynomial.X j))) = f Polynomial.X * ratio j
  rw [hX]
  exact hAxis j

end
end BiranII.OriginalFirstPhysicalRatioRosterEntryConstructor
