import BiranIINativeOriginalCountableDirectionDriftModel

namespace BiranII.NativeOriginalCountableDirectionDriftModel.Literal
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSurfaceAffineLabel BiranII.NativeRelativeScalarSection
open scoped AlgebraicGeometry TensorProduct
attribute [local instance] Algebra.TensorProduct.rightAlgebra
set_option autoImplicit false
noncomputable section
universe u w v

/-- Independent raw original-marked model/coordinate/direction/drift
statement. The entire statement is explicitly stated using the original
three already checked providers and not inferred from the imported
declaration. The generator identities are checked separately below:
they are unconditional for every actual chosen chart. -/
theorem literal_actual_native_original_countable_direction_drift_model
    (K : Type u) [Field K] [IsAlgClosed K] [Uncountable K]
    {Y : Scheme.{u}} (π : Y ⟶ Spec (.of K)) [IsProper π] [Smooth π] [IsIntegral Y]
    (hDim : topologicalKrullDim Y = 2)
    (ι : Type w) [Finite ι] (p : ι → (Spec (.of K) ⟶ Y))
    (hbase : ∀ i, p i ≫ π = 𝟙 _)
    (hDistinct : Function.Injective (fun i => p i (⊥ : PrimeSpectrum K)))
    (Marks : ι → Type v) [Finite (Σ i, Marks i)]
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
                        (v₀ i) (p₀ i) (hp₀ i) π₀ (hv₀ i) (hbase₀ i))).toRingHom) ∧
                  ∀ (dir : (Σ i, Marks i) → Fin 2 → K),
                    (∀ i, Pairwise (fun x y : Marks i => dir ⟨i,x⟩ ≠ dir ⟨i,y⟩)) →
                      ∃ (k₁ : Subfield K) (hle : k₀ ≤ k₁) (dir₁ : (Σ i, Marks i) → Fin 2 → k₁)
                          (drift : (Σ i, Marks i) → Fin 2 → K),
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
                          AlgebraicIndependent k₁ (fun x : (Σ i, Marks i) × Fin 2 => drift x.1 x.2) ∧
                          (∀ (F : Type u) [Field F] [Algebra K F],
                            let _ : Algebra k₁ F := ((algebraMap K F).comp k₁.subtype).toAlgebra
                            ∀ (t : F), Transcendental K t →
                            AlgebraicIndependent k₁ (fun x : (Σ i, Marks i) × Fin 2 =>
                              t * algebraMap K F (dir x.1 x.2) + t^2 * algebraMap K F (drift x.1 x.2))) ∧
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
                                  (originalSurfaceAffinePointCoeff (v₀ i) (p₀ i) (hp₀ i) π₀ (hv₀ i) (hbase₀ i))).toRingHom) ∧
                            ∃ (vN : ∀ i, Spec (.of (L i)) ⟶ Y) (hOpenN : ∀ i, IsOpenImmersion (vN i))
                                (hvN : ∀ i, vN i ≫ π = δ₁ i) (hOwnN : ∀ i, Set.range (p i) ⊆ Set.range (vN i)),
                              let _ : ∀ i, IsOpenImmersion (vN i) := hOpenN
                              (∀ i, IsPullback (vN i) (γ₁ i) a₁ (v₁ i) ∧ vN i ≫ a₁ = γ₁ i ≫ v₁ i) ∧
                              (∀ i, Etale (Spec.map (CommRingCat.ofHom (coordN i).toRingHom))) ∧
                              (∀ i, RingHom.ker (originalSurfaceAffinePointCoeff
                                (vN i) (p i) (hOwnN i) π (hvN i) (hbase i)).toRingHom =
                                  Ideal.span (Set.range fun j : Fin 2 => coordN i (MvPolynomial.X j))) ∧
                              (∀ i, (ξ i).hom ≫ vN i = v i) ∧
                              (∀ i, (ξ i).hom ≫ Spec.map (CommRingCat.ofHom (coordN i).toRingHom) =
                                Spec.map (CommRingCat.ofHom (coordD i).toRingHom)) ∧
                              (∀ i, Spec.map (CommRingCat.ofHom
                                (nativeRelativeScalarSectionRetraction (S := K)
                                  (originalSurfaceAffinePointCoeff (v₀ i) (p₀ i) (hp₀ i) π₀ (hv₀ i) (hbase₀ i))).toRingHom) ≫
                                    (ξ i).hom ≫ vN i = p i) :=
  actual_native_exists_original_countable_direction_drift_model K π hDim ι p hbase hDistinct Marks s hs

/-- Both extra literal generator readbacks hold for every chosen old
model affine chart, independently of the giant existential telescope.
Consequently the preceding raw theorem retains both these original
and enlarged scalar coordinate identities on its actual witnesses. -/
theorem literal_actual_native_original_and_enlarged_axis_generator_readbacks
    (K : Type u) [Field K] (k₀ k₁ : Subfield K) (hle : k₀ ≤ k₁)
    (ι : Type w) (A : ι → CommRingCat.{u}) [∀ i, Algebra k₀ (A i)]
    (coord₀ : ∀ i, MvPolynomial (Fin 2) k₀ →ₐ[k₀] A i) :
    let _ : Algebra k₀ k₁ := (Subfield.inclusion hle).toAlgebra
    (∀ i (j : Fin 2), nativeRelativeScalarSectionCoordinates (S := K) (coord₀ i) (MvPolynomial.X j) =
      (1 : K) ⊗ₜ[k₀] coord₀ i (MvPolynomial.X j)) ∧
    (∀ i (j : Fin 2), nativeRelativeScalarSectionCoordinates (S := k₁) (coord₀ i) (MvPolynomial.X j) =
      (1 : k₁) ⊗ₜ[k₀] coord₀ i (MvPolynomial.X j)) := by
  let _ : Algebra k₀ k₁ := (Subfield.inclusion hle).toAlgebra
  exact ⟨fun i => actual_native_relative_scalar_section_coordinates_X (S := K) (coord₀ i),
    fun i => actual_native_relative_scalar_section_coordinates_X (S := k₁) (coord₀ i)⟩

end
end BiranII.NativeOriginalCountableDirectionDriftModel.Literal
