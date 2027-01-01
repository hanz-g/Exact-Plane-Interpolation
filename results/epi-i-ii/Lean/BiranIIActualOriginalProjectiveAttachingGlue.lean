import BiranIINativeRetainedProjectiveTwistAction
import BiranIINativePullbackTopUnitNaturality

/-! The original gluing map is the literal composite of the old
and inner attaching-line isomorphisms and the actual projective
automorphism. Its pulled-back old trace line is identified with
the actual inner trace line, and section values are the canonical
native projective twisting pullback. No numerical seam action
is substituted for this geometric map. -/
namespace BiranII.NativeOriginalProjectiveAttachingGlue
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open EPI.ActualNativePullbackSections NativePullbackTopUnitNaturality
open NativeRetainedBinaryProjectiveAutomorphism NativeRetainedProjectiveTwistAction
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

private theorem nativeAttachingGlueValue
    {R S P : Scheme.{u}} (w₀ : R ≅ P) (wI : S ≅ P) (γ : P ≅ P) (φ : S ≅ R)
    (h : φ.hom ≫ w₀.hom = wI.hom ≫ γ.hom)
    (T : P.Modules) {M₀ : R.Modules} {MI : S.Modules}
    (e₀ : M₀ ≅ (pullback w₀.hom).obj T)
    (eI : MI ≅ (pullback wI.hom).obj T)
    (eγ : (pullback γ.hom).obj T ≅ T) :
    ∃ eφ : (pullback φ.hom).obj M₀ ≅ MI,
      ∀ (s : Γ(M₀,⊤)) (t : Γ(T,⊤)),
        e₀.hom.app ⊤ s = actualNativePullSection w₀.hom T ⊤ t →
        eI.hom.app ⊤ (eφ.hom.app ⊤ (actualNativePullSection φ.hom M₀ ⊤ s)) =
          actualNativePullSection wI.hom T ⊤
            (eγ.hom.app ⊤ (actualNativePullSection γ.hom T ⊤ t)) := by
  let C₀ := (pullback φ.hom).mapIso e₀
  let C₁ := (pullbackComp φ.hom w₀.hom).app T
  let C₂ := (pullbackCongr h).app T
  let C₃ := ((pullbackComp wI.hom γ.hom).app T).symm
  let C₄ := (pullback wI.hom).mapIso eγ
  let eφ : (pullback φ.hom).obj M₀ ≅ MI := C₀ ≪≫ C₁ ≪≫ C₂ ≪≫ C₃ ≪≫ C₄ ≪≫ eI.symm
  refine ⟨eφ,?_⟩
  intro s t ht
  let q₀ : Γ((pullback φ.hom).obj M₀,⊤) := actualNativePullSection φ.hom M₀ ⊤ s
  let q₁ : Γ((pullback φ.hom).obj ((pullback w₀.hom).obj T),⊤) :=
    actualNativePullSection φ.hom ((pullback w₀.hom).obj T) ⊤
      (actualNativePullSection w₀.hom T ⊤ t)
  let q₂ : Γ((pullback (φ.hom ≫ w₀.hom)).obj T,⊤) :=
    actualNativePullSection (φ.hom ≫ w₀.hom) T ⊤ t
  let q₃ : Γ((pullback (wI.hom ≫ γ.hom)).obj T,⊤) :=
    actualNativePullSection (wI.hom ≫ γ.hom) T ⊤ t
  let z : Γ((pullback γ.hom).obj T,⊤) := actualNativePullSection γ.hom T ⊤ t
  let q₄ : Γ((pullback wI.hom).obj ((pullback γ.hom).obj T),⊤) :=
    actualNativePullSection wI.hom ((pullback γ.hom).obj T) ⊤ z
  let q₅ : Γ((pullback wI.hom).obj T,⊤) :=
    actualNativePullSection wI.hom T ⊤ (eγ.hom.app ⊤ z)
  have h₀ : C₀.hom.app ⊤ q₀ = q₁ :=
    (actual_native_pullback_top_unit_naturality φ.hom e₀.hom s).trans
      (congrArg (actualNativePullSection φ.hom ((pullback w₀.hom).obj T) ⊤) ht)
  have h₁ : C₁.hom.app ⊤ q₁ = q₂ :=
    actual_native_pullback_top_unit_comp w₀.hom φ.hom T t
  have h₂ : C₂.hom.app ⊤ q₂ = q₃ :=
    actual_native_pullback_top_unit_congr h T t
  have h₃ : C₃.hom.app ⊤ q₃ = q₄ :=
    actualNativePullSection_comp γ.hom wI.hom T ⊤ t
  have h₄ : C₄.hom.app ⊤ q₄ = q₅ :=
    actual_native_pullback_top_unit_naturality wI.hom eγ.hom z
  have h₅ : eI.hom.app ⊤ (eI.inv.app ⊤ q₅) = q₅ :=
    congrArg (fun a : (pullback wI.hom).obj T ⟶ (pullback wI.hom).obj T =>
      a.app ⊤ q₅) eI.inv_hom_id
  change eI.hom.app ⊤ (eI.inv.app ⊤
    (C₄.hom.app ⊤ (C₃.hom.app ⊤ (C₂.hom.app ⊤ (C₁.hom.app ⊤
      (C₀.hom.app ⊤ q₀)))))) = q₅
  rw [h₀,h₁,h₂,h₃,h₄,h₅]

theorem actual_native_original_projective_attaching_glue
    (k : Type u) [Field k] [Infinite k] {R S : Scheme.{u}}
    (r₀ : R ⟶ Spec (CommRingCat.of k)) (rI : S ⟶ Spec (CommRingCat.of k))
    (w₀ : R ≅ Proj (MvPolynomial.homogeneousSubmodule {a : Option (Fin 2) // a ≠ none} k))
    (wI : S ≅ Proj (MvPolynomial.homogeneousSubmodule {a : Option (Fin 2) // a ≠ none} k))
    (h₀ : w₀.hom ≫ Proj.toSpecCoeff (R := k)
      (MvPolynomial.homogeneousSubmodule {a : Option (Fin 2) // a ≠ none} k) = r₀)
    (hI : wI.hom ≫ Proj.toSpecCoeff (R := k)
      (MvPolynomial.homogeneousSubmodule {a : Option (Fin 2) // a ≠ none} k) = rI)
    (d : ℕ) {M₀ : R.Modules} {MI : S.Modules}
    (e₀ : M₀ ≅ (pullback w₀.hom).obj (Proj.twistingSheaf
      (MvPolynomial.homogeneousSubmodule {a : Option (Fin 2) // a ≠ none} k) (d : ℤ)))
    (eI : MI ≅ (pullback wI.hom).obj (Proj.twistingSheaf
      (MvPolynomial.homogeneousSubmodule {a : Option (Fin 2) // a ≠ none} k) (d : ℤ)))
    (g : (k × k) ≃ₗ[k] (k × k)) :
    let T := Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule {a : Option (Fin 2) // a ≠ none} k) (d : ℤ)
    let γ := actualRetainedProjectiveLinearIso k g
    let φ := (wI ≪≫ γ) ≪≫ w₀.symm
    φ.hom ≫ r₀ = rI ∧
    ∃ eφ : (pullback φ.hom).obj M₀ ≅ MI,
      ∀ (s : Γ(M₀,⊤)) (t : Γ(T,⊤)),
        e₀.hom.app ⊤ s = actualNativePullSection w₀.hom T ⊤ t →
        eI.hom.app ⊤ (eφ.hom.app ⊤ (actualNativePullSection φ.hom M₀ ⊤ s)) =
          actualNativePullSection wI.hom T ⊤
            ((actualRetainedProjectiveTwistIso k g d).hom.app ⊤
              (actualNativePullSection γ.hom T ⊤ t)) := by
  intro T γ φ
  have hComp : φ.hom ≫ w₀.hom = wI.hom ≫ γ.hom := by
    change ((wI.hom ≫ γ.hom) ≫ w₀.inv) ≫ w₀.hom = wI.hom ≫ γ.hom
    simp [Category.assoc]
  have hγ : γ.hom ≫ Proj.toSpecCoeff (R := k)
      (MvPolynomial.homogeneousSubmodule {a : Option (Fin 2) // a ≠ none} k) =
        Proj.toSpecCoeff (R := k) (MvPolynomial.homogeneousSubmodule {a : Option (Fin 2) // a ≠ none} k) :=
    actual_retained_projective_linear_iso_ground k g
  have hφ : φ.hom ≫ r₀ = rI := by
    rw [← h₀,← Category.assoc,hComp,Category.assoc,hγ,hI]
  exact ⟨hφ,nativeAttachingGlueValue w₀ wI γ φ hComp T e₀ eI
    (actualRetainedProjectiveTwistIso k g d)⟩

end
end BiranII.NativeOriginalProjectiveAttachingGlue
