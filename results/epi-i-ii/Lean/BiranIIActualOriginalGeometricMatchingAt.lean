import BiranIIActualOriginalOrdinaryMatchingTuples
import BiranIINativePullbackTraceSectionsIso

/-! The literal M_phi for any genuine attaching scheme isomorphism
and any actual trace-line identification: pull the old native
restricted section back along phi and compare it with the inner
native restriction. Its matching space equals the exact previously
verified tuple submodule in the fixed canonical trace coordinates. -/
namespace BiranII.NativeOriginalGeometricMatchingAt
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open NativeClosedLineDiagram NativePushforwardGlobalSectionsCokernel
open NativeIsoGroundGlobalSections NativePullbackTraceSectionsIso
open NativeCentralFixedOuterLayerMap NativeAttachingTraceTopLayerRange
open NativeOriginalOrdinaryMatchingTuples
open Module LinearMap
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

def nativeActualOriginalAttachingGlueIso
    (k : Type u) [Field k] {X₀ R B : Scheme.{u}}
    [X₀.Over (Spec (CommRingCat.of k))] [R.Over (Spec (CommRingCat.of k))]
    [B.Over (Spec (CommRingCat.of k))]
    (j : R ⟶ X₀) [j.IsOver (Spec (CommRingCat.of k))]
    (M₀ : X₀.Modules) (D : B.IdealSheafData) (L : B.Modules)
    (φ : D.subscheme ≅ R)
    (hφ : φ.hom ≫ (R ↘ Spec (CommRingCat.of k)) = D.subschemeι ≫ (B ↘ Spec (CommRingCat.of k)))
    (eφ : (pullback φ.hom).obj ((pullback j).obj M₀) ≅ (pullback D.subschemeι).obj L) :
    Γ(nativePushPullLine j M₀,⊤) ≃ₗ[k] Γ(nativePushPullLine D.subschemeι L,⊤) := by
  let _ : D.subscheme.Over (Spec (CommRingCat.of k)) := ⟨D.subschemeι ≫ (B ↘ Spec (CommRingCat.of k))⟩
  let _ : D.subschemeι.IsOver (Spec (CommRingCat.of k)) := ⟨rfl⟩
  let _ : φ.hom.IsOver (Spec (CommRingCat.of k)) := ⟨hφ⟩
  let V := (pullback j).obj M₀
  let W := (pullback D.subschemeι).obj L
  exact (nativeActualPushforwardGlobalSectionsEquiv k j V).trans
    ((nativeActualIsoPullbackGroundSections k φ V).trans
      ((nativeActualModuleIsoGroundSections k eφ).trans
        (nativeActualPushforwardGlobalSectionsEquiv k D.subschemeι W).symm))

def nativeOriginalOldBinaryCoefficientIso
    (k : Type u) [Field k] [Infinite k] {X₀ R : Scheme.{u}}
    [X₀.Over (Spec (CommRingCat.of k))] [R.Over (Spec (CommRingCat.of k))]
    (j : R ⟶ X₀) [j.IsOver (Spec (CommRingCat.of k))]
    (M₀ : X₀.Modules) (d : ℕ)
    (w : R ≅ Proj (MvPolynomial.homogeneousSubmodule {a : Option (Fin 2) // a ≠ none} k))
    (hW : w.hom ≫ Proj.toSpecCoeff (R := k)
      (MvPolynomial.homogeneousSubmodule {a : Option (Fin 2) // a ≠ none} k) =
      (R ↘ Spec (CommRingCat.of k)))
    (e : (pullback j).obj M₀ ≅ (pullback w.hom).obj
      (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule {a : Option (Fin 2) // a ≠ none} k) (d : ℤ))) :
    Γ(nativePushPullLine j M₀,⊤) ≃ₗ[k] Layer k d := by
  let _ : (Proj (MvPolynomial.homogeneousSubmodule {a : Option (Fin 2) // a ≠ none} k)).Over
      (Spec (CommRingCat.of k)) := ⟨Proj.toSpecCoeff (R := k)
        (MvPolynomial.homogeneousSubmodule {a : Option (Fin 2) // a ≠ none} k)⟩
  let _ : w.hom.IsOver (Spec (CommRingCat.of k)) := ⟨hW⟩
  let T := Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule {a : Option (Fin 2) // a ≠ none} k) (d : ℤ)
  let U := nativeActualPushforwardGlobalSectionsEquiv k j ((pullback j).obj M₀)
  let F := nativePullbackTraceSectionsIso k w T e
  let P := nativeAttachingTraceBinaryLayerIso k d
  exact (U.trans F).trans P

def nativeOriginalGeometricMatchingAt
    {k : Type u} [Field k] {I : Type u} {X₀ : Scheme.{u}}
    [X₀.Over (Spec (CommRingCat.of k))]
    (M₀ : X₀.Modules) (R B : I → Scheme.{u})
    [∀ i, (R i).Over (Spec (CommRingCat.of k))] [∀ i, (B i).Over (Spec (CommRingCat.of k))]
    (j : ∀ i, R i ⟶ X₀) [∀ i, (j i).IsOver (Spec (CommRingCat.of k))]
    (D : ∀ i, (B i).IdealSheafData) (L : ∀ i, (B i).Modules)
    (φ : ∀ i, (D i).subscheme ≅ R i)
    (hφ : ∀ i, (φ i).hom ≫ (R i ↘ Spec (CommRingCat.of k)) =
      (D i).subschemeι ≫ (B i ↘ Spec (CommRingCat.of k)))
    (eφ : ∀ i, (pullback (φ i).hom).obj ((pullback (j i)).obj M₀) ≅
      (pullback (D i).subschemeι).obj (L i)) :
    Submodule k (Γ(M₀,⊤) × (∀ i, Γ(L i,⊤))) :=
  multiSeam
    (fun i => (nativeActualOriginalAttachingGlueIso k (j i) M₀ (D i) (L i)
      (φ i) (hφ i) (eφ i)).toLinearMap.comp
        (nativeActualGroundSectionsMap k (nativePushPullLineUnit (j i) M₀)))
    (fun i => nativeActualGroundSectionsMap k (nativePushPullLineUnit (D i).subschemeι (L i)))

theorem actual_native_original_arbitrary_geometric_matching
    (k : Type u) [Field k] [Infinite k] {I : Type u} {X₀ : Scheme.{u}}
    [X₀.Over (Spec (CommRingCat.of k))]
    (M₀ : X₀.Modules) (R B : I → Scheme.{u})
    [∀ i, (R i).Over (Spec (CommRingCat.of k))] [∀ i, (B i).Over (Spec (CommRingCat.of k))]
    (j : ∀ i, R i ⟶ X₀) [∀ i, (j i).IsOver (Spec (CommRingCat.of k))]
    (d : I → ℕ)
    (w : ∀ i, R i ≅ Proj (MvPolynomial.homogeneousSubmodule {a : Option (Fin 2) // a ≠ none} k))
    (hW : ∀ i, (w i).hom ≫ Proj.toSpecCoeff (R := k)
      (MvPolynomial.homogeneousSubmodule {a : Option (Fin 2) // a ≠ none} k) =
      (R i ↘ Spec (CommRingCat.of k)))
    (e₀ : ∀ i, (pullback (j i)).obj M₀ ≅ (pullback (w i).hom).obj
      (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule {a : Option (Fin 2) // a ≠ none} k) (d i : ℤ)))
    (D : ∀ i, (B i).IdealSheafData) (L : ∀ i, (B i).Modules)
    (eS : ∀ i, Γ(nativePushPullLine (D i).subschemeι (L i),⊤) ≃ₗ[k] Layer k (d i))
    (φ : ∀ i, (D i).subscheme ≅ R i)
    (hφ : ∀ i, (φ i).hom ≫ (R i ↘ Spec (CommRingCat.of k)) =
      (D i).subschemeι ≫ (B i ↘ Spec (CommRingCat.of k)))
    (eφ : ∀ i, (pullback (φ i).hom).obj ((pullback (j i)).obj M₀) ≅
      (pullback (D i).subschemeι).obj (L i)) :
    let c (i : I) := nativeOriginalOldBinaryCoefficientIso k (j i) M₀ (d i) (w i) (hW i) (e₀ i)
    let eG (i : I) := nativeActualOriginalAttachingGlueIso k (j i) M₀ (D i) (L i)
      (φ i) (hφ i) (eφ i)
    let a (i : I) := (c i).symm.trans ((eG i).trans (eS i))
    nativeOriginalGeometricMatchingAt M₀ R B j D L φ hφ eφ =
      nativeOriginalOrdinaryMatchingTuple M₀ B D L d
        (fun i => nativeFixedOldAttachingLayerMap k (j i) M₀ (d i) (w i) (hW i) (e₀ i)) eS a := by
  intro c eG a
  unfold nativeOriginalGeometricMatchingAt nativeOriginalOrdinaryMatchingTuple
  apply congrArg (fun f => multiSeam f
    (fun i => nativeActualGroundSectionsMap k (nativePushPullLineUnit (D i).subschemeι (L i))))
  funext i
  apply LinearMap.ext
  intro x
  let v : Γ(nativePushPullLine (j i) M₀,⊤) :=
    nativeActualGroundSectionsMap k (nativePushPullLineUnit (j i) M₀) x
  have hR : nativeFixedOldAttachingLayerMap k (j i) M₀ (d i) (w i) (hW i) (e₀ i) x =
      c i v := rfl
  change eG i v = (eS i).symm (a i
    (nativeFixedOldAttachingLayerMap k (j i) M₀ (d i) (w i) (hW i) (e₀ i) x))
  rw [hR]
  change eG i v = (eS i).symm (eS i (eG i ((c i).symm (c i v))))
  rw [(c i).symm_apply_apply,(eS i).symm_apply_apply]

end
end BiranII.NativeOriginalGeometricMatchingAt
