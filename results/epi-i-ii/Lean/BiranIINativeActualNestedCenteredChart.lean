import BiranIINativeCenteredModelChartFieldComparison
import AuditBiranIINativeNestedScalarChartLiteral

/-! Extend a genuinely chosen affine coordinate chart through a nested
actual field model. Both old and new field-model maps are the given
Cartesian maps. The original scalar chart is not reselected: the
canonical tensor comparison identifies the new scalar chart with that
very original arrow into Y, as well as the centered coordinates and
the marked point. -/
namespace BiranII.NativeActualNestedCenteredChart
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSurfaceAffineLabel BiranII.NativeRelativeScalarSection
open BiranII.NativeCenteredModelChartFieldComparison
open BiranII.NativeNestedScalarChart.Literal
open scoped AlgebraicGeometry TensorProduct
attribute [local instance] Algebra.TensorProduct.rightAlgebra
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_nested_centered_chart_same_original
    (R S K A : Type u) [Field R] [Field S] [Field K] [CommRing A]
    [Algebra R S] [Algebra R K] [Algebra S K] [IsScalarTower R S K] [Algebra R A]
    {Y₀ Y₁ Y : Scheme.{u}}
    (π₀ : Y₀ ⟶ Spec (.of R)) (π₁ : Y₁ ⟶ Spec (.of S)) (π : Y ⟶ Spec (.of K))
    (a₀ : Y ⟶ Y₀) (a₁ : Y ⟶ Y₁) (b : Y₁ ⟶ Y₀)
    (H₀ : IsPullback b π₁ π₀ (Spec.map (CommRingCat.ofHom (algebraMap R S))))
    (H₁ : IsPullback a₁ π π₁ (Spec.map (CommRingCat.ofHom (algebraMap S K))))
    (H : IsPullback a₀ π π₀ (Spec.map (CommRingCat.ofHom (algebraMap R K))))
    (ha : a₁ ≫ b = a₀)
    (p₀ : Spec (.of R) ⟶ Y₀) (p₁ : Spec (.of S) ⟶ Y₁) (p : Spec (.of K) ⟶ Y)
    (hp₀ : p₀ ≫ π₀ = 𝟙 _) (hp₁ : p₁ ≫ π₁ = 𝟙 _) (hp : p ≫ π = 𝟙 _)
    (hMark₀ : Spec.map (CommRingCat.ofHom (algebraMap R S)) ≫ p₀ = p₁ ≫ b)
    (hMark₁ : Spec.map (CommRingCat.ofHom (algebraMap S K)) ≫ p₁ = p ≫ a₁)
    (v₀ : Spec (.of A) ⟶ Y₀) [IsOpenImmersion v₀]
    (hv₀ : v₀ ≫ π₀ = Spec.map (CommRingCat.ofHom (algebraMap R A)))
    (hOwn₀ : Set.range p₀ ⊆ Set.range v₀)
    (coord₀ : MvPolynomial (Fin 2) R →ₐ[R] A)
    (hEta₀ : Etale (Spec.map (CommRingCat.ofHom coord₀.toRingHom)))
    (hKer₀ : RingHom.ker (originalSurfaceAffinePointCoeff v₀ p₀ hOwn₀ π₀ hv₀ hp₀).toRingHom =
      Ideal.span (Set.range fun j : Fin 2 => coord₀ (MvPolynomial.X j)))
    (vD : Spec (.of (K ⊗[R] A)) ⟶ Y)
    (hD : vD ≫ a₀ = Spec.map (CommRingCat.ofHom (algebraMap A (K ⊗[R] A))) ≫ v₀)
    (hDπ : vD ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K (K ⊗[R] A)))) :
    let B := S ⊗[R] A
    let L := K ⊗[S] B
    let coord₁ := nativeRelativeScalarSectionCoordinates (S := S) coord₀
    let coordN := nativeRelativeScalarSectionCoordinates (S := K) coord₁
    let coordD := nativeRelativeScalarSectionCoordinates (S := K) coord₀
    let γ₀ : Spec (.of B) ⟶ Spec (.of A) := Spec.map (CommRingCat.ofHom (algebraMap A B))
    let γ₁ : Spec (.of L) ⟶ Spec (.of B) := Spec.map (CommRingCat.ofHom (algebraMap B L))
    let δ₀ : Spec (.of B) ⟶ Spec (.of S) := Spec.map (CommRingCat.ofHom (algebraMap S B))
    let δ₁ : Spec (.of L) ⟶ Spec (.of K) := Spec.map (CommRingCat.ofHom (algebraMap K L))
    let ξ := Scheme.Spec.mapIso (Algebra.TensorProduct.cancelBaseChange R S K K A).toRingEquiv.toCommRingCatIso.op
    ∃ (v₁ : Spec (.of B) ⟶ Y₁) (hOpen₁ : IsOpenImmersion v₁) (hv₁ : v₁ ≫ π₁ = δ₀)
        (hOwn₁ : Set.range p₁ ⊆ Set.range v₁),
      let _ : IsOpenImmersion v₁ := hOpen₁
      IsPullback v₁ γ₀ b v₀ ∧ v₁ ≫ b = γ₀ ≫ v₀ ∧
      Etale (Spec.map (CommRingCat.ofHom coord₁.toRingHom)) ∧
      RingHom.ker (originalSurfaceAffinePointCoeff v₁ p₁ hOwn₁ π₁ hv₁ hp₁).toRingHom =
        Ideal.span (Set.range fun j : Fin 2 => coord₁ (MvPolynomial.X j)) ∧
      (originalSurfaceAffinePointCoeff v₁ p₁ hOwn₁ π₁ hv₁ hp₁).toRingHom =
        (nativeRelativeScalarSectionRetraction (S := S)
          (originalSurfaceAffinePointCoeff v₀ p₀ hOwn₀ π₀ hv₀ hp₀)).toRingHom ∧
      ∃ (vN : Spec (.of L) ⟶ Y) (hOpenN : IsOpenImmersion vN) (hvN : vN ≫ π = δ₁)
          (hOwnN : Set.range p ⊆ Set.range vN),
        let _ : IsOpenImmersion vN := hOpenN
        IsPullback vN γ₁ a₁ v₁ ∧ vN ≫ a₁ = γ₁ ≫ v₁ ∧
        Etale (Spec.map (CommRingCat.ofHom coordN.toRingHom)) ∧
        RingHom.ker (originalSurfaceAffinePointCoeff vN p hOwnN π hvN hp).toRingHom =
          Ideal.span (Set.range fun j : Fin 2 => coordN (MvPolynomial.X j)) ∧
        ξ.hom ≫ vN = vD ∧
        ξ.hom ≫ Spec.map (CommRingCat.ofHom coordN.toRingHom) =
          Spec.map (CommRingCat.ofHom coordD.toRingHom) ∧
        Spec.map (CommRingCat.ofHom
          (nativeRelativeScalarSectionRetraction (S := K)
            (originalSurfaceAffinePointCoeff v₀ p₀ hOwn₀ π₀ hv₀ hp₀)).toRingHom) ≫ ξ.hom ≫ vN = p := by
  intro B L coord₁ coordN coordD γ₀ γ₁ δ₀ δ₁ ξ
  obtain ⟨v₁,hOpen₁,hv₁,hOwn₁,HC₀,hvB,_hRead₁,hρ₁,hEta₁,hKer₁⟩ :=
    actual_native_centered_model_chart_field_comparison R S π₀ π₁ b H₀
      v₀ hv₀ p₀ hp₀ hOwn₀ p₁ hp₁ hMark₀ coord₀ hEta₀ hKer₀
  let _ : IsOpenImmersion v₁ := hOpen₁
  obtain ⟨vN,hOpenN,hvN,hOwnN,HC₁,hvA₁,hReadN,_hρN,hEtaN,hKerN⟩ :=
    actual_native_centered_model_chart_field_comparison S K π₁ π a₁ H₁
      v₁ hv₁ p₁ hp₁ hOwn₁ p hp hMark₁ coord₁ hEta₁ hKer₁
  let _ : IsOpenImmersion vN := hOpenN
  have hN : vN ≫ a₀ = γ₁ ≫ γ₀ ≫ v₀ := by
    calc
      _ = (vN ≫ a₁) ≫ b := by rw [Category.assoc,ha]
      _ = (γ₁ ≫ v₁) ≫ b := congrArg (fun f => f ≫ b) hvA₁
      _ = γ₁ ≫ (v₁ ≫ b) := Category.assoc _ _ _
      _ = _ := congrArg (fun f => γ₁ ≫ f) hvB
  have hSame : ξ.hom ≫ vN = vD :=
    literal_actual_native_nested_scalar_chart_same_original_map R S K A a₀ π₀ π H
      v₀ vD vN hD hN hDπ hvN
  let ρ₀ : A →ₐ[R] R := originalSurfaceAffinePointCoeff v₀ p₀ hOwn₀ π₀ hv₀ hp₀
  obtain ⟨hCoord,hMark⟩ :=
    literal_actual_native_nested_scalar_chart_coordinates_and_mark R S K A coord₀ ρ₀
  have hρ₁' : originalSurfaceAffinePointCoeff v₁ p₁ hOwn₁ π₁ hv₁ hp₁ =
      nativeRelativeScalarSectionRetraction (S := S) ρ₀ :=
    AlgHom.toRingHom_injective hρ₁
  have hm : Spec.map (CommRingCat.ofHom
      (nativeRelativeScalarSectionRetraction (S := K) ρ₀).toRingHom) ≫ ξ.hom ≫ vN = p := by
    calc
      _ = (Spec.map (CommRingCat.ofHom
        (nativeRelativeScalarSectionRetraction (S := K) ρ₀).toRingHom) ≫ ξ.hom) ≫ vN :=
        (Category.assoc _ _ _).symm
      _ = Spec.map (CommRingCat.ofHom
        (nativeRelativeScalarSectionRetraction (S := K)
          (nativeRelativeScalarSectionRetraction (S := S) ρ₀)).toRingHom) ≫ vN :=
        congrArg (fun f => f ≫ vN) hMark
      _ = _ := by rw [← hρ₁']; exact hReadN
  exact ⟨v₁,hOpen₁,hv₁,hOwn₁,HC₀,hvB,hEta₁,hKer₁,hρ₁,
    vN,hOpenN,hvN,hOwnN,HC₁,hvA₁,hEtaN,hKerN,hSame,hCoord,hm⟩

end
end BiranII.NativeActualNestedCenteredChart
