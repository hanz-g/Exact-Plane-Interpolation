import BiranIINativeCountableMarkedModelEnlarge
import BiranIINativeActualNestedCenteredChart
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyIntegral
import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-! Enlarge the already chosen actual countable model to include every
finite selected intrinsic direction coordinate before independent
drift is chosen. Each chosen centered model chart is extended, and
the literal original scalar chart, original coordinate morphism and
same old mark are retained by the canonical nested field comparison.
The model and chart inputs are exactly the actual witnesses of the
original countable proper chart model construction. -/
namespace BiranII.NativeActualDirectionCoefficientChartEnlarge
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSurfaceAffineLabel BiranII.NativeRelativeScalarSection
open BiranII.NativeCountableMarkedModelEnlarge BiranII.NativeActualNestedCenteredChart
open scoped AlgebraicGeometry TensorProduct
attribute [local instance] Algebra.TensorProduct.rightAlgebra
set_option autoImplicit false
noncomputable section
universe u w v

theorem actual_native_enlarge_direction_coefficients_same_chosen_chart_roster
    (K : Type u) [Field K] [IsAlgClosed K] (k₀ : Subfield K) [Countable k₀]
    {Y₀ Y : Scheme.{u}} (π₀ : Y₀ ⟶ Spec (.of k₀))
    [IsProper π₀] [SmoothOfRelativeDimension 2 π₀] [GeometricallyIntegral π₀]
    (π : Y ⟶ Spec (.of K)) (a : Y ⟶ Y₀)
    (H : IsPullback a π π₀ (Spec.map (CommRingCat.ofHom k₀.subtype)))
    (ι : Type w) [Finite ι]
    (p₀ : ι → (Spec (.of k₀) ⟶ Y₀)) (p : ι → (Spec (.of K) ⟶ Y))
    (hp₀ : ∀ i, p₀ i ≫ π₀ = 𝟙 _) (hp : ∀ i, p i ≫ π = 𝟙 _)
    (hMark : ∀ i, Spec.map (CommRingCat.ofHom k₀.subtype) ≫ p₀ i = p i ≫ a)
    (A : ι → CommRingCat.{u}) [∀ i, Algebra k₀ (A i)]
    (v₀ : ∀ i, Spec (A i) ⟶ Y₀) [∀ i, IsOpenImmersion (v₀ i)]
    (hv₀ : ∀ i, v₀ i ≫ π₀ = Spec.map (CommRingCat.ofHom (algebraMap k₀ (A i))))
    (hOwn₀ : ∀ i, Set.range (p₀ i) ⊆ Set.range (v₀ i))
    (hAvoid₀ : ∀ i j : ι, j ≠ i → Disjoint (Set.range (v₀ i)) (Set.range (p₀ j)))
    (coord₀ : ∀ i, MvPolynomial (Fin 2) k₀ →ₐ[k₀] A i)
    (hEta₀ : ∀ i, Etale (Spec.map (CommRingCat.ofHom (coord₀ i).toRingHom)))
    (hKer₀ : ∀ i, RingHom.ker (originalSurfaceAffinePointCoeff
      (v₀ i) (p₀ i) (hOwn₀ i) π₀ (hv₀ i) (hp₀ i)).toRingHom =
        Ideal.span (Set.range fun j : Fin 2 => coord₀ i (MvPolynomial.X j)))
    (vD : ∀ i, Spec (.of (K ⊗[k₀] (A i))) ⟶ Y)
    (hD : ∀ i, vD i ≫ a =
      Spec.map (CommRingCat.ofHom (algebraMap (A i) (K ⊗[k₀] (A i)))) ≫ v₀ i)
    (hDπ : ∀ i, vD i ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K (K ⊗[k₀] (A i)))))
    (Marks : ι → Type v) [Finite (Σ i, Marks i)]
    (dir : (Σ i, Marks i) → Fin 2 → K)
    (hDir : ∀ i, Pairwise (fun x y : Marks i => dir ⟨i,x⟩ ≠ dir ⟨i,y⟩)) :
    ∃ (k₁ : Subfield K) (hle : k₀ ≤ k₁) (dir₁ : (Σ i, Marks i) → Fin 2 → k₁),
      let _ : Algebra k₀ k₁ := (Subfield.inclusion hle).toAlgebra
      let _ : IsScalarTower k₀ k₁ K := IsScalarTower.of_algebraMap_eq' (RingHom.ext fun _ => rfl)
      let μ := Spec.map (CommRingCat.ofHom (Subfield.inclusion hle))
      let ν₁ := Spec.map (CommRingCat.ofHom k₁.subtype)
      let Y₁ := pullback π₀ μ
      let b : Y₁ ⟶ Y₀ := pullback.fst π₀ μ
      let π₁ : Y₁ ⟶ Spec (.of k₁) := pullback.snd π₀ μ
      ∃ (a₁ : Y ⟶ Y₁) (p₁ : ι → (Spec (.of k₁) ⟶ Y₁)) (hp₁ : ∀ i, p₁ i ≫ π₁ = 𝟙 _),
        Countable k₁ ∧ IsAlgClosed k₁ ∧
        (∀ x j, (dir₁ x j : K) = dir x j) ∧
        (∀ i, Pairwise (fun x y : Marks i => dir₁ ⟨i,x⟩ ≠ dir₁ ⟨i,y⟩)) ∧
        IsPullback a₁ π π₁ ν₁ ∧ a₁ ≫ b = a ∧
        (∀ i, p₁ i ≫ b = μ ≫ p₀ i) ∧ (∀ i, ν₁ ≫ p₁ i = p i ≫ a₁) ∧
        IsProper π₁ ∧ SmoothOfRelativeDimension 2 π₁ ∧ GeometricallyIntegral π₁ ∧
        let B (i : ι) := k₁ ⊗[k₀] (A i)
        let L (i : ι) := K ⊗[k₁] (B i)
        let coord₁ (i : ι) := nativeRelativeScalarSectionCoordinates (S := k₁) (coord₀ i)
        let coordN (i : ι) := nativeRelativeScalarSectionCoordinates (S := K) (coord₁ i)
        let coordD (i : ι) := nativeRelativeScalarSectionCoordinates (S := K) (coord₀ i)
        let γ₀ (i : ι) : Spec (.of (B i)) ⟶ Spec (A i) :=
          Spec.map (CommRingCat.ofHom (algebraMap (A i) (B i)))
        let γ₁ (i : ι) : Spec (.of (L i)) ⟶ Spec (.of (B i)) :=
          Spec.map (CommRingCat.ofHom (algebraMap (B i) (L i)))
        let δ₀ (i : ι) : Spec (.of (B i)) ⟶ Spec (.of k₁) :=
          Spec.map (CommRingCat.ofHom (algebraMap k₁ (B i)))
        let δ₁ (i : ι) : Spec (.of (L i)) ⟶ Spec (.of K) :=
          Spec.map (CommRingCat.ofHom (algebraMap K (L i)))
        let ξ (i : ι) := Scheme.Spec.mapIso
          (Algebra.TensorProduct.cancelBaseChange k₀ k₁ K K (A i)).toRingEquiv.toCommRingCatIso.op
        ∃ (v₁ : ∀ i, Spec (.of (B i)) ⟶ Y₁) (hOpen₁ : ∀ i, IsOpenImmersion (v₁ i))
            (hv₁ : ∀ i, v₁ i ≫ π₁ = δ₀ i) (hOwn₁ : ∀ i, Set.range (p₁ i) ⊆ Set.range (v₁ i)),
          let _ : ∀ i, IsOpenImmersion (v₁ i) := hOpen₁
          (∀ i, IsPullback (v₁ i) (γ₀ i) b (v₀ i) ∧ v₁ i ≫ b = γ₀ i ≫ v₀ i) ∧
          (∀ i j : ι, j ≠ i → Disjoint (Set.range (v₁ i)) (Set.range (p₁ j))) ∧
          Function.Injective (fun i => p₁ i (⊥ : PrimeSpectrum k₁)) ∧
          (∀ i, Etale (Spec.map (CommRingCat.ofHom (coord₁ i).toRingHom))) ∧
          (∀ i, RingHom.ker (originalSurfaceAffinePointCoeff
            (v₁ i) (p₁ i) (hOwn₁ i) π₁ (hv₁ i) (hp₁ i)).toRingHom =
              Ideal.span (Set.range fun j : Fin 2 => coord₁ i (MvPolynomial.X j))) ∧
          (∀ i, (originalSurfaceAffinePointCoeff
            (v₁ i) (p₁ i) (hOwn₁ i) π₁ (hv₁ i) (hp₁ i)).toRingHom =
              (nativeRelativeScalarSectionRetraction (S := k₁)
                (originalSurfaceAffinePointCoeff (v₀ i) (p₀ i) (hOwn₀ i) π₀ (hv₀ i) (hp₀ i))).toRingHom) ∧
          ∃ (vN : ∀ i, Spec (.of (L i)) ⟶ Y) (hOpenN : ∀ i, IsOpenImmersion (vN i))
              (hvN : ∀ i, vN i ≫ π = δ₁ i) (hOwnN : ∀ i, Set.range (p i) ⊆ Set.range (vN i)),
            let _ : ∀ i, IsOpenImmersion (vN i) := hOpenN
            (∀ i, IsPullback (vN i) (γ₁ i) a₁ (v₁ i) ∧ vN i ≫ a₁ = γ₁ i ≫ v₁ i) ∧
            (∀ i, Etale (Spec.map (CommRingCat.ofHom (coordN i).toRingHom))) ∧
            (∀ i, RingHom.ker (originalSurfaceAffinePointCoeff
              (vN i) (p i) (hOwnN i) π (hvN i) (hp i)).toRingHom =
                Ideal.span (Set.range fun j : Fin 2 => coordN i (MvPolynomial.X j))) ∧
            (∀ i, (ξ i).hom ≫ vN i = vD i) ∧
            (∀ i, (ξ i).hom ≫ Spec.map (CommRingCat.ofHom (coordN i).toRingHom) =
              Spec.map (CommRingCat.ofHom (coordD i).toRingHom)) ∧
            (∀ i, Spec.map (CommRingCat.ofHom
              (nativeRelativeScalarSectionRetraction (S := K)
                (originalSurfaceAffinePointCoeff (v₀ i) (p₀ i) (hOwn₀ i) π₀ (hv₀ i) (hp₀ i))).toRingHom) ≫
                  (ξ i).hom ≫ vN i = p i) := by
  classical
  let d : (Σ i, Marks i) × Fin 2 → K := fun x => dir x.1 x.2
  have hd : (Set.range d).Countable := Set.countable_range d
  obtain ⟨k₁,hle,a₁,p₁,hCount,hClosed,hS,_hInc,_hTower,H₁,hF,hpP,hpF,hpRead⟩ :=
    actual_native_enlarge_countable_marked_field_model K k₀ π₀ π a H ι p₀ p hp₀ hp hMark
      (Set.range d) hd
  let _ : Algebra k₀ k₁ := (Subfield.inclusion hle).toAlgebra
  let _ : IsScalarTower k₀ k₁ K := IsScalarTower.of_algebraMap_eq' (RingHom.ext fun _ => rfl)
  let μ := Spec.map (CommRingCat.ofHom (Subfield.inclusion hle))
  let Y₁ := pullback π₀ μ
  let b : Y₁ ⟶ Y₀ := pullback.fst π₀ μ
  let π₁ : Y₁ ⟶ Spec (.of k₁) := pullback.snd π₀ μ
  let dir₁ (x : Σ i, Marks i) (j : Fin 2) : k₁ := ⟨dir x j,hS ⟨(x,j),rfl⟩⟩
  have hDir₁ (i : ι) : Pairwise (fun x y : Marks i => dir₁ ⟨i,x⟩ ≠ dir₁ ⟨i,y⟩) := by
    intro x y hxy he
    apply hDir i hxy
    funext j
    exact congrArg (fun z : k₁ => (z : K)) (congrFun he j)
  have H₀' : IsPullback b π₁ π₀ (Spec.map (CommRingCat.ofHom (algebraMap k₀ k₁))) :=
    IsPullback.of_hasPullback π₀ μ
  have H₁' : IsPullback a₁ π π₁ (Spec.map (CommRingCat.ofHom (algebraMap k₁ K))) := H₁
  have H' : IsPullback a π π₀ (Spec.map (CommRingCat.ofHom (algebraMap k₀ K))) := H
  have hMark₀' (i : ι) :
      Spec.map (CommRingCat.ofHom (algebraMap k₀ k₁)) ≫ p₀ i = p₁ i ≫ b := (hpF i).symm
  have hMark₁' (i : ι) :
      Spec.map (CommRingCat.ofHom (algebraMap k₁ K)) ≫ p₁ i = p i ≫ a₁ := hpRead i
  let B (i : ι) := k₁ ⊗[k₀] (A i)
  let γ₀ (i : ι) : Spec (.of (B i)) ⟶ Spec (A i) :=
    Spec.map (CommRingCat.ofHom (algebraMap (A i) (B i)))
  have hEach (i : ι) :=
    actual_native_nested_centered_chart_same_original k₀ k₁ K (A i) π₀ π₁ π a a₁ b
      H₀' H₁' H' hF (p₀ i) (p₁ i) (p i) (hp₀ i) (hpP i) (hp i)
      (hMark₀' i) (hMark₁' i) (v₀ i) (hv₀ i) (hOwn₀ i) (coord₀ i) (hEta₀ i) (hKer₀ i)
      (vD i) (hD i) (hDπ i)
  choose v₁ hOpen₁ hv₁ hOwn₁ hData₁ using hEach
  let _ : ∀ i, IsOpenImmersion (v₁ i) := hOpen₁
  have hEachN (i : ι) := (hData₁ i).2.2.2.2.2
  choose vN hOpenN hvN hOwnN hDataN using hEachN
  let _ : ∀ i, IsOpenImmersion (vN i) := hOpenN
  have hAvoid₁ (i j : ι) (hj : j ≠ i) : Disjoint (Set.range (v₁ i)) (Set.range (p₁ j)) := by
    apply Set.disjoint_left.mpr
    rintro z ⟨x,hx⟩ ⟨y,hy⟩
    have hLeft : (v₀ i) (γ₀ i x) = b (v₁ i x) :=
      congrArg (fun f : Spec (.of (B i)) ⟶ Y₀ => f x) (hData₁ i).2.1.symm
    have hRight : p₀ j (μ y) = b (p₁ j y) :=
      congrArg (fun f : Spec (.of k₁) ⟶ Y₀ => f y) (hMark₀' j)
    exact Set.disjoint_left.mp (hAvoid₀ i j hj)
      (show b z ∈ Set.range (v₀ i) from ⟨γ₀ i x,hLeft.trans (congrArg b hx)⟩)
      (show b z ∈ Set.range (p₀ j) from ⟨μ y,hRight.trans (congrArg b hy)⟩)
  have hDistinct₁ : Function.Injective (fun i => p₁ i (⊥ : PrimeSpectrum k₁)) := by
    intro i j hij
    by_contra hNe
    exact Set.disjoint_left.mp (hAvoid₁ i j (Ne.symm hNe))
      (hOwn₁ i ⟨(⊥ : PrimeSpectrum k₁),rfl⟩) ⟨(⊥ : PrimeSpectrum k₁),hij.symm⟩
  have hProper₁ : IsProper π₁ := inferInstance
  have hSmooth₁ : SmoothOfRelativeDimension 2 π₁ := inferInstance
  have hIntegral₁ : GeometricallyIntegral π₁ := inferInstance
  exact ⟨k₁,hle,dir₁,a₁,p₁,hpP,hCount,hClosed,fun _ _ => rfl,hDir₁,H₁,hF,hpF,hpRead,
    hProper₁,hSmooth₁,hIntegral₁,v₁,hOpen₁,hv₁,hOwn₁,
    fun i => ⟨(hData₁ i).1,(hData₁ i).2.1⟩,hAvoid₁,hDistinct₁,
    fun i => (hData₁ i).2.2.1, fun i => (hData₁ i).2.2.2.1, fun i => (hData₁ i).2.2.2.2.1,
    vN,hOpenN,hvN,hOwnN,fun i => ⟨(hDataN i).1,(hDataN i).2.1⟩,
    fun i => (hDataN i).2.2.1, fun i => (hDataN i).2.2.2.1,
    fun i => (hDataN i).2.2.2.2.1, fun i => (hDataN i).2.2.2.2.2.1,
    fun i => (hDataN i).2.2.2.2.2.2⟩

end
end BiranII.NativeActualDirectionCoefficientChartEnlarge
