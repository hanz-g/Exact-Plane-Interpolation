import BiranIINativeActualProjectedJointChartRoster
import AuditBiranIINativeOrderedJointCoordinateGenericPointLiteral

/-! Actual original physical generic marked surface and the SAME chosen
enlarged countable model. Compose both actual Cartesian squares, project
the original physical marks into the original chosen affine charts,
retain the exact joint independent coordinates, and construct the actual
native ordered generic point with every projected label. No rechoose
of a marked surface, coordinates, or field isomorphism. -/
namespace BiranII.NativePhysicalProjectedChartGenericPoint
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open BiranII.NativeRelativeScalarSection BiranII.NativeActualEnlargedChartPoint
open BiranII.NativeOrderedSchemePower BiranII.NativeOrderedDistinctConfiguration
open EPI.NativeOrderedCountableConfiguration
open scoped AlgebraicGeometry TensorProduct
attribute [local instance] Algebra.TensorProduct.rightAlgebra
set_option autoImplicit false
noncomputable section
universe u w v

theorem actual_native_physical_projected_chart_generic_point
    (R S k K : Type u) [Field R] [Field S] [Field k] [Field K]
    [Algebra R S] [Algebra R k] [Algebra S k] [IsScalarTower R S k] [Algebra k K]
    {Y Y₁ P : Scheme.{u}}
    (π : Y ⟶ Spec (.of k)) (π₁ : Y₁ ⟶ Spec (.of S))
    [GeometricallyIntegral π₁] [LocallyOfFiniteType π₁] [IsSeparated π₁]
    (b : Y ⟶ Y₁)
    (H₁ : IsPullback b π π₁ (Spec.map (CommRingCat.ofHom (algebraMap S k))))
    (f : P ⟶ Y) (s : P ⟶ Spec (.of K))
    (H : IsPullback f s π (Spec.map (CommRingCat.ofHom (algebraMap k K))))
    (ι : Type w) (Marks : ι → Type v) (N : ℕ) (e : Fin N ≃ (Σ i, Marks i))
    (A : ι → Type u) [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)]
    (coord₀ : ∀ i, MvPolynomial (Fin 2) R →ₐ[R] A i)
    (vD : ∀ i, Spec (.of (k ⊗[R] A i)) ⟶ Y)
    (v₁ : ∀ i, Spec (.of (S ⊗[R] A i)) ⟶ Y₁) [∀ i, IsOpenImmersion (v₁ i)]
    (hv₁ : ∀ i, v₁ i ≫ π₁ = Spec.map (CommRingCat.ofHom (algebraMap S (S ⊗[R] A i))))
    (hEta₁ : ∀ i, Etale (Spec.map (CommRingCat.ofHom
      (nativeRelativeScalarSectionCoordinates (S := S) (coord₀ i)).toRingHom)))
    (vN : ∀ i, Spec (.of (k ⊗[S] (S ⊗[R] A i))) ⟶ Y)
    (hVN : ∀ i, vN i ≫ b =
      Spec.map (CommRingCat.ofHom (algebraMap (S ⊗[R] A i)
        (k ⊗[S] (S ⊗[R] A i)))) ≫ v₁ i)
    (hSame : ∀ i,
      (Scheme.Spec.mapIso
        (Algebra.TensorProduct.cancelBaseChange R S k k (A i)).toRingEquiv.toCommRingCatIso.op).hom
        ≫ vN i = vD i)
    (mF : (Σ i, Marks i) → (Spec (.of K) ⟶ P))
    (hSF : ∀ a, mF a ≫ s = 𝟙 _)
    (hDisj : Pairwise (fun a b => Disjoint ((mF a).ker.support : Set P)
      ((mF b).ker.support : Set P)))
    (Q : ∀ a : Σ i, Marks i, k ⊗[R] A a.1 →ₐ[k] K)
    (hRead : ∀ a, mF a ≫ f = Spec.map (CommRingCat.ofHom (Q a).toRingHom) ≫ vD a.1)
    (hAI : let _ : Algebra S K := ((algebraMap k K).comp (algebraMap S k)).toAlgebra
      AlgebraicIndependent S (fun a : (Σ i, Marks i) × Fin 2 =>
        Q a.1 (nativeRelativeScalarSectionCoordinates (S := k) (coord₀ a.1.1) (MvPolynomial.X a.2)))) :
    let _ : Algebra S K := ((algebraMap k K).comp (algebraMap S k)).toAlgebra
    IsPullback (f ≫ b) s π₁ (Spec.map (CommRingCat.ofHom (algebraMap S K))) ∧
    ∃ qF : Spec (.of K) ⟶ orderedPower π₁ N,
      qF ≫ orderedGround π₁ N = Spec.map (CommRingCat.ofHom (algebraMap S K)) ∧
      (∀ a, mF a ≫ (f ≫ b) = qF ≫ orderedProjection π₁ N (e.symm a)) ∧
      qF (genericPoint (Spec (.of K))) = (by
        let _ : IsIntegral (orderedPower π₁ N) := actual_orderedPower_integral S π₁ N
        exact genericPoint (orderedPower π₁ N)) ∧
      qF (genericPoint (Spec (.of K))) ∈ orderedDistinctOpen π₁ N := by
  classical
  let _ : Algebra S K := ((algebraMap k K).comp (algebraMap S k)).toAlgebra
  let m (a : Σ i, Marks i) := mF a ≫ f
  have hGround (a : Σ i, Marks i) : m a ≫ π =
      Spec.map (CommRingCat.ofHom (algebraMap k K)) := by
    change (mF a ≫ f) ≫ π = _
    calc
      _ = mF a ≫ (f ≫ π) := Category.assoc _ _ _
      _ = mF a ≫ (s ≫ Spec.map (CommRingCat.ofHom (algebraMap k K))) :=
        congrArg (fun g => mF a ≫ g) H.w
      _ = (mF a ≫ s) ≫ Spec.map (CommRingCat.ofHom (algebraMap k K)) :=
        (Category.assoc _ _ _).symm
      _ = _ := by rw [hSF a,Category.id_comp]
  have hInject : Function.Injective mF := by
    intro x y hxy
    by_contra hne
    have hx : mF x (⊥ : PrimeSpectrum K) ∈ ((mF x).ker.support : Set P) := by
      rw [Scheme.Hom.support_ker]
      exact subset_closure (Set.mem_range_self _)
    have hy : mF x (⊥ : PrimeSpectrum K) ∈ ((mF y).ker.support : Set P) := by
      simpa only [← hxy] using hx
    exact (Set.disjoint_left.1 (hDisj hne)) hx hy
  have hDistinct : Function.Injective m := by
    intro x y hxy
    apply hInject
    apply H.hom_ext
    · exact hxy
    · exact (hSF x).trans (hSF y).symm
  have hComp : Spec.map (CommRingCat.ofHom (algebraMap S K)) =
      Spec.map (CommRingCat.ofHom (algebraMap k K)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap S k)) :=
    Spec.map_comp (CommRingCat.ofHom (algebraMap S k))
      (CommRingCat.ofHom (algebraMap k K))
  have hP : IsPullback (f ≫ b) s π₁ (Spec.map (CommRingCat.ofHom (algebraMap S K))) := by
    rw [hComp]
    exact H.paste_horiz H₁
  obtain ⟨hRead₁,hAI₁,hDistinct₁⟩ :=
    BiranII.NativeActualProjectedJointChartRoster.actual_native_projected_joint_chart_roster
      R S k K π π₁ b H₁ ι Marks A coord₀ vD v₁ vN hVN hSame
      m Q hRead hGround hDistinct hAI
  let A' (i : ι) := CommAlgCat.of S (S ⊗[R] A i)
  let Q₁ (a : Σ i, Marks i) := nativeActualEnlargedChartPoint R S k K (A a.1) (Q a)
  obtain ⟨qF,hGF,hPF,hGen,hD⟩ :=
    BiranII.NativeOrderedJointCoordinateGenericPoint.Literal.literal_actual_native_original_labelled_generic_configuration
      S K π₁ ι Marks N e A' v₁ hv₁
      (fun i => nativeRelativeScalarSectionCoordinates (S := S) (coord₀ i))
      hEta₁ (fun a => m a ≫ b) Q₁ hRead₁ hDistinct₁ hAI₁
  refine ⟨hP,qF,hGF,?_,hGen,hD⟩
  intro a
  calc
    _ = (mF a ≫ f) ≫ b := (Category.assoc _ _ _).symm
    _ = m (e (e.symm a)) ≫ b :=
      congrArg (fun z => m z ≫ b) (e.apply_symm_apply a).symm
    _ = _ := (hPF (e.symm a)).symm

end
end BiranII.NativePhysicalProjectedChartGenericPoint
