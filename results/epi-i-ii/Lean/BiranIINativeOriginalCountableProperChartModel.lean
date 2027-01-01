import BiranIINativeOriginalCountableProperSurfaceModel
import BiranIINativeOriginalCountableChartRoster

/-! The same actual proper smooth marked surface has a countable model
and a centered affine coordinate roster on that model, with the
literal scalar extension of every chosen chart and exact original
marked point readback. Both existence results are actual providers;
neither a proper finite stage nor an original affine chart is a
hypothesis. -/
namespace BiranII.NativeOriginalCountableProperChartModel
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSurfaceAffineLabel BiranII.NativeRelativeScalarSection
open BiranII.NativeOriginalCountableProperSurfaceModel BiranII.NativeOriginalCountableChartRoster
open scoped AlgebraicGeometry TensorProduct
attribute [local instance] Algebra.TensorProduct.rightAlgebra
set_option autoImplicit false
noncomputable section
universe u w

theorem actual_native_exists_original_countable_proper_chart_model
    (K : Type u) [Field K] [IsAlgClosed K]
    {Y : Scheme.{u}} (π : Y ⟶ Spec (.of K)) [IsProper π] [Smooth π] [IsIntegral Y]
    (hDim : topologicalKrullDim Y = 2)
    (ι : Type w) [Finite ι] (p : ι → (Spec (.of K) ⟶ Y))
    (hbase : ∀ i, p i ≫ π = 𝟙 _)
    (hDistinct : Function.Injective (fun i => p i (⊥ : PrimeSpectrum K)))
    (s : Set K) (hs : s.Countable) :
    ∃ (k₀ : Subfield K) (_hCount : Countable k₀) (_hClosed : IsAlgClosed k₀)
        (Y₀ : Scheme.{u}) (π₀ : Y₀ ⟶ Spec (.of k₀)) (a : Y ⟶ Y₀)
        (p₀ : ι → (Spec (.of k₀) ⟶ Y₀)) (hbase₀ : ∀ i, p₀ i ≫ π₀ = 𝟙 _),
      s ⊆ (k₀ : Set K) ∧
      IsPullback a π π₀ (Spec.map (CommRingCat.ofHom k₀.subtype)) ∧
      (∀ i, Spec.map (CommRingCat.ofHom k₀.subtype) ≫ p₀ i = p i ≫ a) ∧
      Function.Injective (fun i => p₀ i (⊥ : PrimeSpectrum k₀)) ∧
      IsProper π₀ ∧ SmoothOfRelativeDimension 2 π₀ ∧ IsIntegral Y₀ ∧
      GeometricallyIntegral π₀ ∧
          ∃ (A : ι → CommRingCat.{u}) (alg : ∀ i, Algebra k₀ (A i)),
            let _ : ∀ i, Algebra k₀ (A i) := alg
            ∃ (v₀ : ∀ i, Spec (A i) ⟶ Y₀)
              (hv₀ : ∀ i, v₀ i ≫ π₀ = Spec.map (CommRingCat.ofHom (algebraMap k₀ (A i))))
              (hOpen₀ : ∀ i, IsOpenImmersion (v₀ i)) (hp₀ : ∀ i, Set.range (p₀ i) ⊆ Set.range (v₀ i)),
              let _ : ∀ i, IsOpenImmersion (v₀ i) := hOpen₀
              ∃ coord₀ : ∀ i, MvPolynomial (Fin 2) k₀ →ₐ[k₀] A i,
                (∀ i l : ι, l ≠ i → Disjoint (Set.range (v₀ i)) (Set.range (p₀ l))) ∧
                (∀ i, Etale (Spec.map (CommRingCat.ofHom (coord₀ i).toRingHom))) ∧
                (∀ i, RingHom.ker (originalSurfaceAffinePointCoeff
                  (v₀ i) (p₀ i) (hp₀ i) π₀ (hv₀ i) (hbase₀ i)).toRingHom =
                  Ideal.span (Set.range fun j : Fin 2 => coord₀ i (MvPolynomial.X j))) ∧
                (∀ i, Countable (A i)) ∧
                let L (i : ι) := K ⊗[k₀] (A i)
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
  obtain ⟨k₀,Y₀,π₀,a,p₀,hCount,hClosed,hS,H,hbase₀,hMarks,hDistinct₀,
    hProper,hRelDim,hIntegral,hGeom⟩ :=
    actual_native_exists_original_countable_proper_surface_model K π hDim ι p hbase hDistinct s hs
  let _ : Countable k₀ := hCount
  let _ : IsAlgClosed k₀ := hClosed
  let _ : IsProper π₀ := hProper
  let _ : SmoothOfRelativeDimension 2 π₀ := hRelDim
  let _ : IsSeparated π₀ := inferInstance
  have H' : IsPullback a π π₀
      (Spec.map (CommRingCat.ofHom (algebraMap k₀ K))) := H
  have hMarks' : ∀ i, Spec.map (CommRingCat.ofHom (algebraMap k₀ K)) ≫ p₀ i =
      p i ≫ a := hMarks
  have hCharts :=
    actual_native_original_countable_chart_roster k₀ K π₀ π a H' ι p₀ p hbase₀ hbase
      hMarks' hDistinct
  exact ⟨k₀,hCount,hClosed,Y₀,π₀,a,p₀,hbase₀,hS,H,hMarks,hDistinct₀,hProper,hRelDim,hIntegral,
    hGeom,hCharts⟩

end
end BiranII.NativeOriginalCountableProperChartModel
