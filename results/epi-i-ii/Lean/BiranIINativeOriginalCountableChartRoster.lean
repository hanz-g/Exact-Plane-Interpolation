import BiranIIOriginalSurfaceMarkedCoordinateRoster
import BiranIINativeCenteredModelChartFieldComparison
import BiranIINativeCountableAffineStage
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-! The actual marked smooth model admits a chosen centered affine
coordinate roster over its field. Choose it there, then extend that
very roster to the original marked surface along the given Cartesian
map. The original labels determine the model labels; no auxiliary
replacement marks or coordinate data are assumed. -/
namespace BiranII.NativeOriginalCountableChartRoster
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSurfaceAffineLabel BiranII.NativeRelativeScalarSection
open BiranII.NativeCenteredModelChartFieldComparison
open BiranII.OriginalSurfaceMarkedCoordinateRoster
open scoped AlgebraicGeometry TensorProduct
attribute [local instance] Algebra.TensorProduct.rightAlgebra
set_option autoImplicit false
noncomputable section
universe u w

theorem actual_native_original_countable_chart_roster
    (k K : Type u) [Field k] [Field K] [Algebra k K] [Countable k] [IsAlgClosed k]
    {Y₀ Y : Scheme.{u}} (π₀ : Y₀ ⟶ Spec (.of k))
    [SmoothOfRelativeDimension 2 π₀] [IsSeparated π₀]
    (π : Y ⟶ Spec (.of K)) (a : Y ⟶ Y₀)
    (H : IsPullback a π π₀ (Spec.map (CommRingCat.ofHom (algebraMap k K))))
    (ι : Type w) [Finite ι]
    (p₀ : ι → (Spec (.of k) ⟶ Y₀)) (p : ι → (Spec (.of K) ⟶ Y))
    (hbase₀ : ∀ i, p₀ i ≫ π₀ = 𝟙 _) (hbase : ∀ i, p i ≫ π = 𝟙 _)
    (hMarks : ∀ i, Spec.map (CommRingCat.ofHom (algebraMap k K)) ≫ p₀ i = p i ≫ a)
    (hDistinct : Function.Injective (fun i => p i (⊥ : PrimeSpectrum K))) :
    ∃ (A : ι → CommRingCat.{u}) (alg : ∀ i, Algebra k (A i)),
      let _ : ∀ i, Algebra k (A i) := alg
      ∃ (v₀ : ∀ i, Spec (A i) ⟶ Y₀)
        (hv₀ : ∀ i, v₀ i ≫ π₀ = Spec.map (CommRingCat.ofHom (algebraMap k (A i))))
        (hOpen₀ : ∀ i, IsOpenImmersion (v₀ i)) (hp₀ : ∀ i, Set.range (p₀ i) ⊆ Set.range (v₀ i)),
        let _ : ∀ i, IsOpenImmersion (v₀ i) := hOpen₀
        ∃ coord₀ : ∀ i, MvPolynomial (Fin 2) k →ₐ[k] A i,
          (∀ i l : ι, l ≠ i → Disjoint (Set.range (v₀ i)) (Set.range (p₀ l))) ∧
          (∀ i, Etale (Spec.map (CommRingCat.ofHom (coord₀ i).toRingHom))) ∧
          (∀ i, RingHom.ker (originalSurfaceAffinePointCoeff
            (v₀ i) (p₀ i) (hp₀ i) π₀ (hv₀ i) (hbase₀ i)).toRingHom =
            Ideal.span (Set.range fun j : Fin 2 => coord₀ i (MvPolynomial.X j))) ∧
          (∀ i, Countable (A i)) ∧
          let L (i : ι) := K ⊗[k] (A i)
          let γ (i : ι) : Spec (.of (L i)) ⟶ Spec (A i) :=
            Spec.map (CommRingCat.ofHom (algebraMap (A i) (L i)))
          let δ (i : ι) : Spec (.of (L i)) ⟶ Spec (.of K) :=
            Spec.map (CommRingCat.ofHom (algebraMap K (L i)))
          let coord (i : ι) := nativeRelativeScalarSectionCoordinates (S := K) (coord₀ i)
          ∃ (v : ∀ i, Spec (.of (L i)) ⟶ Y)
            (hOpen : ∀ i, IsOpenImmersion (v i))
            (hv : ∀ i, v i ≫ π = δ i)
            (hp : ∀ i, Set.range (p i) ⊆ Set.range (v i)),
            let _ : ∀ i, IsOpenImmersion (v i) := hOpen
            (∀ i, IsPullback (v i) (γ i) a (v₀ i) ∧ v i ≫ a = γ i ≫ v₀ i) ∧
            (∀ i l : ι, l ≠ i → Disjoint (Set.range (v i)) (Set.range (p l))) ∧
            (∀ i, Etale (Spec.map (CommRingCat.ofHom (coord i).toRingHom))) ∧
            (∀ i, RingHom.ker (originalSurfaceAffinePointCoeff
              (v i) (p i) (hp i) π (hv i) (hbase i)).toRingHom =
                Ideal.span (Set.range fun j : Fin 2 => coord i (MvPolynomial.X j))) ∧
            (∀ i, (originalSurfaceAffinePointCoeff
              (v i) (p i) (hp i) π (hv i) (hbase i)).toRingHom =
                (nativeRelativeScalarSectionRetraction (S := K) (originalSurfaceAffinePointCoeff
                  (v₀ i) (p₀ i) (hp₀ i) π₀ (hv₀ i) (hbase₀ i))).toRingHom) := by
  classical
  let _ : Smooth π₀ := SmoothOfRelativeDimension.smooth (n := 2) (f := π₀)
  let _ : LocallyOfFiniteType π₀ := inferInstance
  have hDistinct₀ : Function.Injective (fun i => p₀ i (⊥ : PrimeSpectrum k)) := by
    intro i j hij
    have he : (IsLocalRing.closedPoint k : PrimeSpectrum k) = ⊥ := Subsingleton.elim _ _
    have hij' : p₀ i (IsLocalRing.closedPoint k) = p₀ j (IsLocalRing.closedPoint k) := by
      rw [he]
      exact hij
    have hEq : p₀ i = p₀ j := ext_of_apply_closedPoint_eq π₀ (hbase₀ i) (hbase₀ j) hij'
    have hSame : p i = p j := by
      apply H.hom_ext
      · calc
          _ = Spec.map (CommRingCat.ofHom (algebraMap k K)) ≫ p₀ i := (hMarks i).symm
          _ = Spec.map (CommRingCat.ofHom (algebraMap k K)) ≫ p₀ j :=
            congrArg (fun f => Spec.map (CommRingCat.ofHom (algebraMap k K)) ≫ f) hEq
          _ = _ := hMarks j
      · exact (hbase i).trans (hbase j).symm
    exact hDistinct (congrArg (fun f : Spec (.of K) ⟶ Y => f (⊥ : PrimeSpectrum K)) hSame)
  obtain ⟨A,alg,v₀,hv₀,hOpen₀,hp₀,coord₀,hAvoid₀,hEta₀,hKer₀⟩ :=
    actual_original_surface_marked_pruned_coordinate_roster π₀ p₀ hbase₀ hDistinct₀
  let _ : ∀ i, Algebra k (A i) := alg
  let _ : ∀ i, IsOpenImmersion (v₀ i) := hOpen₀
  have hCount (i : ι) : Countable (A i) := by
    let _ : IsOpenImmersion (v₀ i) := hOpen₀ i
    let _ : LocallyOfFiniteType (v₀ i) := inferInstance
    let _ : LocallyOfFiniteType (v₀ i ≫ π₀) := inferInstance
    let _ : Countable Γ(Spec (A i),⊤) :=
      BiranII.NativeCountableAffineStage.actual_native_affine_open_sections_countable
        k (v₀ i ≫ π₀) ⊤ (isAffineOpen_top _)
    exact (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (A i)).inv).injective.countable
  let L (i : ι) := K ⊗[k] (A i)
  let γ (i : ι) : Spec (.of (L i)) ⟶ Spec (A i) :=
    Spec.map (CommRingCat.ofHom (algebraMap (A i) (L i)))
  have hEach (i : ι) :=
    actual_native_centered_model_chart_field_comparison k K π₀ π a H
      (v₀ i) (hv₀ i) (p₀ i) (hbase₀ i) (hp₀ i)
      (p i) (hbase i) (hMarks i) (coord₀ i) (hEta₀ i) (hKer₀ i)
  choose v hOpen hv hp hData using hEach
  let _ : ∀ i, IsOpenImmersion (v i) := hOpen
  have hAvoid (i l : ι) (hl : l ≠ i) : Disjoint (Set.range (v i)) (Set.range (p l)) := by
    apply Set.disjoint_left.mpr
    rintro z ⟨x,hx⟩ ⟨y,hy⟩
    have hLeft : (v₀ i) (γ i x) = a (v i x) :=
      congrArg (fun f : Spec (.of (L i)) ⟶ Y₀ => f x) (hData i).2.1.symm
    have hRight : p₀ l (Spec.map (CommRingCat.ofHom (algebraMap k K)) y) = a (p l y) :=
      congrArg (fun f : Spec (.of K) ⟶ Y₀ => f y) (hMarks l)
    exact Set.disjoint_left.mp (hAvoid₀ i l hl)
      (show a z ∈ Set.range (v₀ i) from ⟨γ i x,hLeft.trans (congrArg a hx)⟩)
      (show a z ∈ Set.range (p₀ l) from
        ⟨Spec.map (CommRingCat.ofHom (algebraMap k K)) y,hRight.trans (congrArg a hy)⟩)
  exact ⟨A,alg,v₀,hv₀,hOpen₀,hp₀,coord₀,hAvoid₀,hEta₀,hKer₀,hCount,v,hOpen,hv,hp,
    fun i => ⟨(hData i).1,(hData i).2.1⟩,hAvoid,
    fun i => (hData i).2.2.2.2.1, fun i => (hData i).2.2.2.2.2,
    fun i => (hData i).2.2.2.1⟩

end
end BiranII.NativeOriginalCountableChartRoster
