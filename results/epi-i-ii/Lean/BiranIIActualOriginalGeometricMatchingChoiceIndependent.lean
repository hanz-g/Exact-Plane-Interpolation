import BiranIIActualOriginalGeometricMatchingAt
import BiranIINativeAttachingLineImageIndependent

/-! The printed M_phi uses an attaching isomorphism phi of the two
actual projective lines. Changing the chosen line identification
over that SAME phi cannot change the matching dimension: the
actual native attaching-line scalar theorem gives equality of
images of the span of every genuine pulled old section. No
arbitrary GL normalization or new rank premise. -/
namespace BiranII.NativeOriginalGeometricMatchingChoiceIndependent
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open NativeClosedLineDiagram NativePushforwardGlobalSectionsCokernel
open NativeIsoGroundGlobalSections NativePullbackTraceSectionsIso
open NativeAttachingLineImageIndependent NativeOriginalGeometricMatchingAt
open Module LinearMap
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

theorem actual_native_original_geometric_matching_choice_independent
    (k : Type u) [Field k] {I : Type u} [Fintype I] [DecidableEq I]
    {X₀ : Scheme.{u}} [X₀.Over (Spec (CommRingCat.of k))]
    (M₀ : X₀.Modules) [Module.Finite k Γ(M₀,⊤)]
    (R B : I → Scheme.{u})
    [∀ i, (R i).Over (Spec (CommRingCat.of k))] [∀ i, (B i).Over (Spec (CommRingCat.of k))]
    (j : ∀ i, R i ⟶ X₀) [∀ i, (j i).IsOver (Spec (CommRingCat.of k))]
    (D : ∀ i, (B i).IdealSheafData) (L : ∀ i, (B i).Modules)
    [∀ i, Module.Finite k Γ(L i,⊤)] (d : I → ℕ)
    (eR : ∀ i, (D i).subscheme ≅ Proj
      (MvPolynomial.homogeneousSubmodule {a : Option (Fin 2) // a ≠ none} k))
    (hR : ∀ i, (eR i).hom ≫ Proj.toSpecCoeff (R := k)
      (MvPolynomial.homogeneousSubmodule {a : Option (Fin 2) // a ≠ none} k) =
      (D i).subschemeι ≫ (B i ↘ Spec (CommRingCat.of k)))
    (eTrace : ∀ i, (pullback (D i).subschemeι).obj (L i) ≅
      (pullback (eR i).hom).obj (Proj.twistingSheaf
        (MvPolynomial.homogeneousSubmodule {a : Option (Fin 2) // a ≠ none} k) (d i : ℤ)))
    (φ : ∀ i, (D i).subscheme ≅ R i)
    (hφ : ∀ i, (φ i).hom ≫ (R i ↘ Spec (CommRingCat.of k)) =
      (D i).subschemeι ≫ (B i ↘ Spec (CommRingCat.of k)))
    (eφ fφ : ∀ i, (pullback (φ i).hom).obj ((pullback (j i)).obj M₀) ≅
      (pullback (D i).subschemeι).obj (L i)) :
    finrank k (nativeOriginalGeometricMatchingAt M₀ R B j D L φ hφ eφ) =
      finrank k (nativeOriginalGeometricMatchingAt M₀ R B j D L φ hφ fφ) := by
  classical
  let r (i : I) := (nativeActualOriginalAttachingGlueIso k (j i) M₀ (D i) (L i)
    (φ i) (hφ i) (eφ i)).toLinearMap.comp
      (nativeActualGroundSectionsMap k (nativePushPullLineUnit (j i) M₀))
  let r' (i : I) := (nativeActualOriginalAttachingGlueIso k (j i) M₀ (D i) (L i)
    (φ i) (hφ i) (fφ i)).toLinearMap.comp
      (nativeActualGroundSectionsMap k (nativePushPullLineUnit (j i) M₀))
  let s (i : I) := nativeActualGroundSectionsMap k (nativePushPullLineUnit (D i).subschemeι (L i))
  have hPoint (i : I) (x : Γ(M₀,⊤)) : r i x ∈ range (s i) ↔ r' i x ∈ range (s i) := by
    let _ : (D i).subscheme.Over (Spec (CommRingCat.of k)) :=
      ⟨(D i).subschemeι ≫ (B i ↘ Spec (CommRingCat.of k))⟩
    let _ : (D i).subschemeι.IsOver (Spec (CommRingCat.of k)) := ⟨rfl⟩
    let _ : (φ i).hom.IsOver (Spec (CommRingCat.of k)) := ⟨hφ i⟩
    let _ : (Proj (MvPolynomial.homogeneousSubmodule {a : Option (Fin 2) // a ≠ none} k)).Over
        (Spec (CommRingCat.of k)) := ⟨Proj.toSpecCoeff (R := k)
          (MvPolynomial.homogeneousSubmodule {a : Option (Fin 2) // a ≠ none} k)⟩
    let _ : (eR i).hom.IsOver (Spec (CommRingCat.of k)) := ⟨hR i⟩
    let A₀ := (pullback (j i)).obj M₀
    let AI := (pullback (D i).subschemeι).obj (L i)
    let V := (pullback (φ i).hom).obj A₀
    let T := Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule {a : Option (Fin 2) // a ≠ none} k) (d i : ℤ)
    let U₀ := nativeActualPushforwardGlobalSectionsEquiv k (j i) A₀
    let UI := nativeActualPushforwardGlobalSectionsEquiv k (D i).subschemeι AI
    let FI := nativePullbackTraceSectionsIso k (eR i) T (eTrace i)
    let c := UI.trans FI
    let Uφ := nativeActualIsoPullbackGroundSections k (φ i) A₀
    let q : Γ(V,⊤) := Uφ (U₀ (nativeActualGroundSectionsMap k (nativePushPullLineUnit (j i) M₀) x))
    let E₁ := nativePullbackTraceSectionsIso k (eR i) T (eφ i ≪≫ eTrace i)
    let E₂ := nativePullbackTraceSectionsIso k (eR i) T (fφ i ≪≫ eTrace i)
    let W := (range (s i)).map c.toLinearMap
    let Q : Submodule k Γ(V,⊤) := Submodule.span k {q}
    have hMap : Q.map E₁.toLinearMap = Q.map E₂.toLinearMap :=
      actual_native_attaching_line_image_independent k
        ((D i).subschemeι ≫ (B i ↘ Spec (CommRingCat.of k))) (eR i) (hR i) (d i)
        V (eφ i ≪≫ eTrace i) (fφ i ≪≫ eTrace i) Q
    have hSpan (u : Γ(V,⊤) ≃ₗ[k] Γ(T,⊤)) :
        Q.map u.toLinearMap ≤ W ↔ u q ∈ W := by
      unfold Q
      rw [Submodule.map_le_iff_le_comap,Submodule.span_singleton_le_iff_mem]
      rfl
    have hMem : E₁ q ∈ W ↔ E₂ q ∈ W := by
      rw [← hSpan E₁,← hSpan E₂,hMap]
    have hValue (e : V ≅ AI) :
        c (nativeActualOriginalAttachingGlueIso k (j i) M₀ (D i) (L i)
          (φ i) (hφ i) e (nativeActualGroundSectionsMap k (nativePushPullLineUnit (j i) M₀) x)) =
          nativePullbackTraceSectionsIso k (eR i) T (e ≪≫ eTrace i) q := by
      let v := nativeActualModuleIsoGroundSections k e
      change FI (UI (UI.symm (v q))) = _
      rw [UI.apply_symm_apply]
      rfl
    have h₁ : c (r i x) = E₁ q := hValue (eφ i)
    have h₂ : c (r' i x) = E₂ q := hValue (fφ i)
    have hTransport (z : Γ(nativePushPullLine (D i).subschemeι (L i),⊤)) :
        z ∈ range (s i) ↔ c z ∈ W := by
      constructor
      · intro hz
        exact Submodule.mem_map.mpr ⟨z,hz,rfl⟩
      · intro hz
        obtain ⟨y,hy,he⟩ := Submodule.mem_map.mp hz
        have h : y = z := c.injective he
        exact h ▸ hy
    have hh : c (r i x) ∈ W ↔ c (r' i x) ∈ W := by rw [h₁,h₂,hMem]
    exact (hTransport _).trans (hh.trans (hTransport _).symm)
  have hAccepted : accepted r (fun i => range (s i)) Finset.univ =
      accepted r' (fun i => range (s i)) Finset.univ := by
    ext x
    unfold accepted
    rw [mem_common,mem_common]
    constructor
    · intro h i hi
      exact (hPoint i x).mp (h i hi)
    · intro h i hi
      exact (hPoint i x).mpr (h i hi)
  change finrank k (multiSeam r s) = finrank k (multiSeam r' s)
  rw [multi_dim,multi_dim,hAccepted]

end
end BiranII.NativeOriginalGeometricMatchingChoiceIndependent
