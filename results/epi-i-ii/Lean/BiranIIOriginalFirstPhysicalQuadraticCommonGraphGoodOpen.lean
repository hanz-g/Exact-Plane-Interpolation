import BiranIIOriginalFirstPhysicalRatioRosterEntryConstructor
import BiranIIOriginalFirstPhysicalSigmaRatioRosterGoodOpen

namespace BiranII.OriginalFirstPhysicalQuadraticCommonGraphGoodOpen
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


open BiranII.OriginalPointedCoordinateGraph BiranII.OriginalFirstGluedRelativeGraphSection
open BiranII.OriginalFirstPhysicalSigmaRosterGoodOpen BiranII.OriginalFirstPhysicalSigmaRatioRosterGoodOpen
universe w'
variable {Marks : ι → Type w'} [Finite (Σ i, Marks i)]
variable [IsSeparated π]
theorem actual_original_first_physical_quadratic_common_graph_roster_good_open
    (t : R) (ht : IsLeftRegular t) (r : R →+* k)
    (h0 : Spec.map (CommRingCat.ofHom r) ≫ originalGluedCommonParameter (k := k) t =
      parameterZero (k := k))
    (hr : ∀ z : k, r (algebraMap k R z) = z) (ht0 : r t = 0)
    (coord : ∀ i, MvPolynomial (Fin 2) k →ₐ[k] A i)
    (b : ∀ a : Σ i, Marks i, A a.1 →ₐ[k] R)
    (dir drift : (Σ i, Marks i) → Fin 2 → k)
    (hDir : ∀ i, Pairwise (fun a b : Marks i => dir ⟨i,a⟩ ≠ dir ⟨i,b⟩))
    (hKer : ∀ i, RingHom.ker (originalSurfaceAffinePointCoeff
      (v := v i) (p := p i) (π := π) (hp := owns i) (hv := hv i) (hpk := hbase i)).toRingHom =
      Ideal.span (Set.range fun j : Fin 2 => coord i (MvPolynomial.X j)))
    (hLabel : ∀ a : Σ i, Marks i, r.comp (b a).toRingHom =
      (originalSurfaceAffinePointCoeff (v := v a.1) (p := p a.1) (π := π)
        (hp := owns a.1) (hv := hv a.1) (hpk := hbase a.1)).toRingHom)
    (hAxes : ∀ (a : Σ i, Marks i) (j : Fin 2),
      b a (coord a.1 (MvPolynomial.X j)) = t * (algebraMap k R (dir a j) + t * algebraMap k R (drift a j))) :
    ∃ M : ∀ i, Marks i → Entry i t r,
      (∀ a : Σ i, Marks i, (M a.1 a.2).graph =
        Polynomial.eval₂RingHom (b a).toRingHom t) ∧
      (∀ (a : Σ i, Marks i) (j : Fin 2),
        (M a.1 a.2).graph (Polynomial.C (coord a.1 (MvPolynomial.X j))) =
        (M a.1 a.2).graph Polynomial.X * (algebraMap k R (dir a j) + t * algebraMap k R (drift a j))) ∧
      let S : Scheme.{u} := Spec (CommRingCat.of R)
      let s₀ : ↥S := Spec.map (CommRingCat.ofHom r) (⊥ : PrimeSpectrum k)
      ∃ e : Γ(S, ⊤), s₀ ∈ S.basicOpen e ∧
        S.basicOpen e ≤ originalFirstPhysicalSigmaRosterGoodOpen
          (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
          (hI := hI) (avoid := avoid) (owns := owns) t r M h0 := by
  classical
  let ratio (a : Σ i, Marks i) (j : Fin 2) : R :=
    algebraMap k R (dir a j) + t * algebraMap k R (drift a j)
  have hResidue (a : Σ i, Marks i) (j : Fin 2) : r (ratio a j) = dir a j := by
    unfold ratio
    rw [map_add,map_mul,hr,ht0,zero_mul,add_zero]
  have H (i : ι) (a : Marks i) :=
    BiranII.OriginalFirstPhysicalRatioRosterEntryConstructor.actual_original_roster_entry_from_common_ratio_graph
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns)
      i t ht r (coord i) (b ⟨i,a⟩) (ratio ⟨i,a⟩) (hKer i) (hLabel ⟨i,a⟩) (hAxes ⟨i,a⟩)
  let M (i : ι) (a : Marks i) : Entry i t r := Classical.choose (H i a)
  have hM (i : ι) (a : Marks i) := Classical.choose_spec (H i a)
  let axis (i : ι) (j : Fin 2) : Polynomial (A i) :=
    Polynomial.C (coord i (MvPolynomial.X j))
  have hAxisMem (i : ι) (j : Fin 2) : axis i j ∈
      originalFirstCenterChartIdeal (v := v i) (π := π) (hv := hv i) (I := I) := by
    let ρ := originalSurfaceAffinePointCoeff (v := v i) (p := p i) (π := π)
      (hp := owns i) (hv := hv i) (hpk := hbase i)
    let J := RingHom.ker ρ.toRingHom
    have h : coord i (MvPolynomial.X j) ∈ J := by
      change coord i (MvPolynomial.X j) ∈ RingHom.ker ρ.toRingHom
      rw [hKer i]
      exact Ideal.subset_span ⟨j,rfl⟩
    have hChart := actual_first_center_chart_ideal_readback
      (v := v i) (π := π) (hv := hv i) (p := p) (hbase := hbase) (i := i)
      (I := I) (avoid := avoid i) (hI := hI) (hp := owns i)
    rw [hChart]
    exact (show J.map Polynomial.C ≤ J.map Polynomial.C ⊔
      Ideal.span ({Polynomial.X} : Set (Polynomial (A i))) from le_sup_left)
        (Ideal.mem_map_of_mem Polynomial.C h)
  refine ⟨M,fun a => (hM a.1 a.2).1,fun a => (hM a.1 a.2).2,?_⟩
  exact exists_original_first_physical_sigma_ratio_roster_principal_good_open
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) t r M h0 axis hAxisMem
    (fun i a => dir ⟨i,a⟩) hDir (fun i a => ratio ⟨i,a⟩)
    (fun i a j => hResidue ⟨i,a⟩ j) (fun i a j => (hM i a).2 j)

end
end BiranII.OriginalFirstPhysicalQuadraticCommonGraphGoodOpen
