import BiranIIOriginalSmoothSurfaceAffineCoordinates
import BiranIIOriginalCenteredEtaleCoordinate
import BiranIIOriginalMarkedEtalePrunedAffineChart
import Mathlib.AlgebraicGeometry.Morphisms.Separated

namespace BiranII.OriginalSurfaceMarkedCoordinateSelection
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSurfaceAffineLabel
open BiranII.OriginalSmoothSurfaceAffineCoordinates BiranII.OriginalCenteredEtaleCoordinate
open BiranII.OriginalMarkedEtalePrunedAffineChart
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w
variable {k : Type u} [Field k] {Y : Scheme.{u}}
variable (π : Y ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 2 π] [IsSeparated π]
variable {ι : Type w} [Finite ι] (p : ι → (Spec (CommRingCat.of k) ⟶ Y))
variable (hbase : ∀ i, p i ≫ π = 𝟙 (Spec (CommRingCat.of k)))

/-- Preserve an arbitrary prescribed neighbourhood when choosing the centred chart. -/
theorem actual_original_surface_marked_coordinate_in_neighbourhood
    (distinct : Function.Injective (fun i => p i (⊥ : PrimeSpectrum k))) (i : ι)
    (W : Y.Opens) (hxW : p i (⊥ : PrimeSpectrum k) ∈ W) :
    ∃ (A : CommRingCat.{u}) (alg : Algebra k A),
      let _ : Algebra k A := alg
      ∃ (v : Spec A ⟶ Y)
        (hv : v ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k A)))
        (hOpen : IsOpenImmersion v) (hp : Set.range (p i) ⊆ Set.range v),
        let _ : IsOpenImmersion v := hOpen
        ∃ coord : MvPolynomial (Fin 2) k →ₐ[k] A,
          (∀ l : ι, l ≠ i → Disjoint (Set.range v) (Set.range (p l))) ∧
          Etale (Spec.map (CommRingCat.ofHom coord.toRingHom)) ∧
          RingHom.ker (originalSurfaceAffinePointCoeff
            (v := v) (p := p i) (hp := hp) (π := π) (hv := hv) (hpk := hbase i)).toRingHom =
            Ideal.span (Set.range fun j : Fin 2 => coord (MvPolynomial.X j)) ∧
          v.opensRange ≤ W := by
  let bad : Set Y := ⋃ l : {l : ι // l ≠ i}, Set.range (p l.1)
  have hclosed (l : ι) : IsClosedImmersion (p l) := by
    let _ : IsClosedImmersion (p l ≫ π) := by rw [hbase l]; infer_instance
    exact IsClosedImmersion.of_comp (p l) π
  have hBad : IsClosed bad := by
    change IsClosed (⋃ l : {l : ι // l ≠ i}, Set.range (p l.1))
    apply isClosed_iUnion_of_finite
    intro l
    let _ : IsClosedImmersion (p l.1) := hclosed l.1
    exact (p l.1).isClosedEmbedding.isClosed_range
  let U : Y.Opens := (⟨badᶜ,hBad.isOpen_compl⟩ : Y.Opens) ⊓ W
  have hxNo : p i (⊥ : PrimeSpectrum k) ∉ bad := by
    intro hx
    obtain ⟨l,hl⟩ := Set.mem_iUnion.mp hx
    obtain ⟨z,hz⟩ := hl
    have hz' : z = (⊥ : PrimeSpectrum k) := Subsingleton.elim _ _
    rw [hz'] at hz
    exact l.2 (distinct hz)
  have hxU : p i (⊥ : PrimeSpectrum k) ∈ U := ⟨hxNo,hxW⟩
  let x : U.toScheme := ⟨p i (⊥ : PrimeSpectrum k),hxU⟩
  obtain ⟨V,hV,_hx,b,coord,hj,hSub,hX,hπ,hEta⟩ :=
    actual_smooth_surface_affine_coordinate_chart_on_open π U x
  let A : Type u := Γ(U.toScheme,V)
  let _ : CommRing A := inferInstanceAs (CommRing (Γ(U.toScheme,V)))
  let _ : Algebra k A := b.toAlgebra
  let j : Spec (CommRingCat.of A) ⟶ Y := hV.fromSpec ≫ U.ι
  let _ : IsOpenImmersion j := hj
  have hp : Set.range (p i) ⊆ Set.range j := by
    rintro _ ⟨z,rfl⟩
    have hz : z = (⊥ : PrimeSpectrum k) := Subsingleton.elim _ _
    rw [hz]
    exact hX
  let rho : A →ₐ[k] k := originalSurfaceAffinePointCoeff (k := k) (A := A)
    j (p i) hp π hπ (hbase i)
  let coord₀ : MvPolynomial (Fin 2) k →ₐ[k] A := originalCenteredCoordinate coord rho
  have hC := actual_original_centered_etale_coordinate coord rho hEta
  let _ : Etale (Spec.map (CommRingCat.ofHom coord₀.toRingHom)) := hC.1
  have hzero : ∀ j₀ : Fin 2, originalSurfaceAffinePointCoeff (k := k) (A := A)
      j (p i) hp π hπ (hbase i) (coord₀ (MvPolynomial.X j₀)) = 0 := hC.2.2
  obtain ⟨d,_hd,hv',hp',hSub',hEta',_hNamed,hKer⟩ :=
    actual_original_marked_etale_pruned_affine_chart (k := k) (A := A)
      π j (p i) hp hπ (hbase i) coord₀ hzero
  let A' := Localization.Away d
  let l : Spec (CommRingCat.of A') ⟶ Spec (CommRingCat.of A) :=
    Spec.map (CommRingCat.ofHom (algebraMap A A'))
  let w : Spec (CommRingCat.of A') ⟶ Y := l ≫ j
  let _ : IsOpenImmersion l := Scheme.isOpenImmersion_SpecMap_localizationAway (R := CommRingCat.of A) d
  let hw : IsOpenImmersion w := inferInstance
  let _ : IsOpenImmersion w := hw
  let coord' : MvPolynomial (Fin 2) k →ₐ[k] A' := (IsScalarTower.toAlgHom k A A').comp coord₀
  have hAvoid (a : ι) (ha : a ≠ i) : Disjoint (Set.range w) (Set.range (p a)) := by
    apply Set.disjoint_left.mpr
    intro y hy hz
    have hyU := hSub (hSub' hy)
    change y ∉ bad ∧ y ∈ W at hyU
    exact hyU.1 (Set.mem_iUnion.mpr ⟨⟨a,ha⟩,hz⟩)
  have hRangeW : w.opensRange ≤ W := by
    intro y hy
    have hyU := hSub (hSub' (show y ∈ Set.range w from hy))
    change y ∉ bad ∧ y ∈ W at hyU
    exact hyU.2

  exact ⟨CommRingCat.of A',inferInstanceAs (Algebra k A'),w,hv',hw,hp',coord',
    hAvoid,hEta',hKer,hRangeW⟩

theorem actual_original_surface_marked_pruned_coordinate_selection
    (distinct : Function.Injective (fun i => p i (⊥ : PrimeSpectrum k))) (i : ι) :
    ∃ (A : CommRingCat.{u}) (alg : Algebra k A),
      let _ : Algebra k A := alg
      ∃ (v : Spec A ⟶ Y)
        (hv : v ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k A)))
        (hOpen : IsOpenImmersion v) (hp : Set.range (p i) ⊆ Set.range v),
        let _ : IsOpenImmersion v := hOpen
        ∃ coord : MvPolynomial (Fin 2) k →ₐ[k] A,
          (∀ l : ι, l ≠ i → Disjoint (Set.range v) (Set.range (p l))) ∧
          Etale (Spec.map (CommRingCat.ofHom coord.toRingHom)) ∧
          RingHom.ker (originalSurfaceAffinePointCoeff
            (v := v) (p := p i) (hp := hp) (π := π) (hv := hv) (hpk := hbase i)).toRingHom =
            Ideal.span (Set.range fun j : Fin 2 => coord (MvPolynomial.X j)) := by
  obtain ⟨A,alg,v,hv,hOpen,hp,coord,hAvoid,hEtale,hKer,_⟩ :=
    actual_original_surface_marked_coordinate_in_neighbourhood π p hbase distinct i ⊤ (TopologicalSpace.Opens.mem_top _)
  exact ⟨A,alg,v,hv,hOpen,hp,coord,hAvoid,hEtale,hKer⟩

end
end BiranII.OriginalSurfaceMarkedCoordinateSelection
