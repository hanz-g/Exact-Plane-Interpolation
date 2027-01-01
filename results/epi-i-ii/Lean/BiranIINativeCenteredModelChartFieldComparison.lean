import BiranIIOriginalSurfaceAffineLabel
import BiranIINativeRelativeScalarEtale
import Mathlib.AlgebraicGeometry.OpenImmersion

/-! Actual scalar extension of a chosen centered étale affine chart on
the same field model. The scalar chart on the original surface is the
literal Spec of the tensor ring and the lift through the given Cartesian
square. The old marked section and its intrinsic retraction are read
back on this very chart, with the actual extended coordinates. -/
namespace BiranII.NativeCenteredModelChartFieldComparison
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSurfaceAffineLabel BiranII.NativeRelativeScalarSection
open scoped TensorProduct
attribute [local instance] Algebra.TensorProduct.rightAlgebra
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_centered_model_chart_field_comparison
    (k K : Type u) [Field k] [Field K] [Algebra k K]
    {Y₀ Y : Scheme.{u}} (π₀ : Y₀ ⟶ Spec (.of k))
    (π : Y ⟶ Spec (.of K)) (a : Y ⟶ Y₀)
    (H : IsPullback a π π₀ (Spec.map (CommRingCat.ofHom (algebraMap k K))))
    {A : Type u} [CommRing A] [Algebra k A]
    (v₀ : Spec (.of A) ⟶ Y₀) [IsOpenImmersion v₀]
    (hv₀ : v₀ ≫ π₀ = Spec.map (CommRingCat.ofHom (algebraMap k A)))
    (q₀ : Spec (.of k) ⟶ Y₀) (hq₀ : q₀ ≫ π₀ = 𝟙 _)
    (hp₀ : Set.range q₀ ⊆ Set.range v₀)
    (q : Spec (.of K) ⟶ Y) (hq : q ≫ π = 𝟙 _)
    (hMark : Spec.map (CommRingCat.ofHom (algebraMap k K)) ≫ q₀ = q ≫ a)
    (coord : MvPolynomial (Fin 2) k →ₐ[k] A)
    (hEta : Etale (Spec.map (CommRingCat.ofHom coord.toRingHom)))
    (hKer : RingHom.ker (originalSurfaceAffinePointCoeff v₀ q₀ hp₀ π₀ hv₀ hq₀).toRingHom =
      Ideal.span (Set.range fun i : Fin 2 => coord (MvPolynomial.X i))) :
    let L := K ⊗[k] A
    let γ : Spec (.of L) ⟶ Spec (.of A) := Spec.map (CommRingCat.ofHom (algebraMap A L))
    let δ : Spec (.of L) ⟶ Spec (.of K) := Spec.map (CommRingCat.ofHom (algebraMap K L))
    let rhoK := nativeRelativeScalarSectionRetraction (S := K)
      (originalSurfaceAffinePointCoeff v₀ q₀ hp₀ π₀ hv₀ hq₀)
    let coordK := nativeRelativeScalarSectionCoordinates (S := K) coord
    ∃ (v : Spec (.of L) ⟶ Y) (hOpen : IsOpenImmersion v)
        (hv : v ≫ π = δ) (hp : Set.range q ⊆ Set.range v),
      let _ : IsOpenImmersion v := hOpen
      IsPullback v γ a v₀ ∧ v ≫ a = γ ≫ v₀ ∧
      Spec.map (CommRingCat.ofHom rhoK.toRingHom) ≫ v = q ∧
      (originalSurfaceAffinePointCoeff v q hp π hv hq).toRingHom = rhoK.toRingHom ∧
      Etale (Spec.map (CommRingCat.ofHom coordK.toRingHom)) ∧
      RingHom.ker (originalSurfaceAffinePointCoeff v q hp π hv hq).toRingHom =
        Ideal.span (Set.range fun i : Fin 2 => coordK (MvPolynomial.X i)) := by
  intro L γ δ rhoK coordK
  let b := CommRingCat.ofHom (algebraMap k K)
  let ν := Spec.map b
  let ρ₀ : A →ₐ[k] k := originalSurfaceAffinePointCoeff v₀ q₀ hp₀ π₀ hv₀ hq₀
  let f₀ : CommRingCat.of A ⟶ CommRingCat.of k := CommRingCat.ofHom ρ₀.toRingHom
  let iA : CommRingCat.of A ⟶ CommRingCat.of L := CommRingCat.ofHom (algebraMap A L)
  let iK : CommRingCat.of K ⟶ CommRingCat.of L := CommRingCat.ofHom (algebraMap K L)
  have Ht : IsPullback γ δ (Spec.map (CommRingCat.ofHom (algebraMap k A))) ν :=
    (isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct k K A)).flip
  have hCart : (γ ≫ v₀) ≫ π₀ = δ ≫ ν := by
    rw [Category.assoc,hv₀]
    exact Ht.w
  let v : Spec (.of L) ⟶ Y := H.lift (γ ≫ v₀) δ hCart
  have hvA : v ≫ a = γ ≫ v₀ := H.lift_fst _ _ _
  have hv : v ≫ π = δ := H.lift_snd _ _ _
  have hBig : IsPullback (v ≫ π) γ ν (v₀ ≫ π₀) := by
    rw [hv,hv₀]
    exact Ht.flip
  have HC : IsPullback v γ a v₀ := hBig.of_right hvA H.flip
  let hOpen : IsOpenImmersion v :=
    MorphismProperty.of_isPullback HC.flip (inferInstance : IsOpenImmersion v₀)
  let _ : IsOpenImmersion v := hOpen
  let f : CommRingCat.of L ⟶ CommRingCat.of K := CommRingCat.ofHom rhoK.toRingHom
  let m : Spec (.of K) ⟶ Spec (.of L) := Spec.map f
  have hG : iA ≫ f = f₀ ≫ b := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    change nativeRelativeScalarSectionRetraction (S := K) ρ₀ ((1 : K) ⊗ₜ[k] x) =
      algebraMap k K (ρ₀ x)
    rw [actual_native_relative_scalar_section_retraction_tmul, Algebra.smul_def, mul_one]
  have hmG : m ≫ γ = ν ≫ Spec.map f₀ := by
    calc
      _ = Spec.map (iA ≫ f) := (Spec.map_comp iA f).symm
      _ = Spec.map (f₀ ≫ b) :=
        congrArg (fun z : CommRingCat.of A ⟶ CommRingCat.of K => Spec.map z) hG
      _ = _ := Spec.map_comp f₀ b
  have hD : iK ≫ f = 𝟙 (CommRingCat.of K) := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    exact (rhoK.commutes x).trans (Algebra.algebraMap_self_apply x)
  have hmD : m ≫ δ = 𝟙 _ := by
    calc
      _ = Spec.map (iK ≫ f) := (Spec.map_comp iK f).symm
      _ = Spec.map (𝟙 (CommRingCat.of K)) :=
        congrArg (fun z : CommRingCat.of K ⟶ CommRingCat.of K => Spec.map z) hD
      _ = _ := Spec.map_id _
  have hqRead : Spec.map f₀ ≫ v₀ = q₀ :=
    original_surface_affine_point_reads_label v₀ q₀ hp₀ π₀ hv₀ hq₀
  have hmV : m ≫ v = q := by
    apply H.hom_ext
    · calc
        _ = m ≫ (γ ≫ v₀) := by rw [Category.assoc,hvA]
        _ = (m ≫ γ) ≫ v₀ := (Category.assoc _ _ _).symm
        _ = (ν ≫ Spec.map f₀) ≫ v₀ := by rw [hmG]
        _ = ν ≫ q₀ := by rw [Category.assoc,hqRead]
        _ = _ := hMark
    · rw [Category.assoc,hv,hmD,hq]
  have hp : Set.range q ⊆ Set.range v := by
    rw [← hmV]
    rintro _ ⟨x,rfl⟩
    exact ⟨m x,rfl⟩
  let ρ : L →ₐ[K] K := originalSurfaceAffinePointCoeff v q hp π hv hq
  have hMapEq : Spec.map (CommRingCat.ofHom ρ.toRingHom) = Spec.map f :=
    (cancel_mono v).1 ((original_surface_affine_point_reads_label v q hp π hv hq).trans hmV.symm)
  have hρ : ρ.toRingHom = rhoK.toRingHom :=
    congrArg (fun z : CommRingCat.of L ⟶ CommRingCat.of K => z.hom) (Spec.map_injective hMapEq)
  have hEta' : Etale (Spec.map (CommRingCat.ofHom coordK.toRingHom)) :=
    (BiranII.NativeRelativeScalarEtale.actual_native_relative_scalar_coordinate_cartesian_etale
      (S := K) coord hEta).2
  have hKer' : RingHom.ker ρ.toRingHom =
      Ideal.span (Set.range fun i : Fin 2 => coordK (MvPolynomial.X i)) := by
    rw [hρ]
    exact actual_native_relative_scalar_centered_section_kernel (S := K) coord ρ₀ hKer
  exact ⟨v,hOpen,hv,hp,HC,hvA,hmV,hρ,hEta',hKer'⟩

end
end BiranII.NativeCenteredModelChartFieldComparison
