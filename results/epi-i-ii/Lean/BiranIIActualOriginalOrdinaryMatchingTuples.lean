import BiranIIActualOriginalOrdinaryInnerExactTrace
import BiranIIJointTraceAction
import BiranIINativeFixedOldAttachingLayerMap

/-! The original simultaneous matching space is now a submodule of
the actual old and actual ordinary inner native section spaces.
The target is the native section space of each same attaching line.
Use the exact already constructed original restriction-square
equivalences, not a new numerical rank hypothesis. -/
namespace BiranII.NativeOriginalOrdinaryMatchingTuples
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules
open NativeClosedLineDiagram NativePushforwardGlobalSectionsCokernel
open NativeOriginalOrdinaryInnerExactTrace OriginalOrdinaryPlaneAttachingDefects
open NativeAttachingTopLayerComparison NativeRetainedBinaryFormEquiv
open NativeCentralFixedOuterLayerMap NativeTopJetTraceMotion
open NativeLinearKernelCokernelSquare JointGluing ProjectiveLabelledHyperplaneMap
open NativeRetainedBinaryProjectiveAutomorphism NativeRetainedProjectiveTwistAction
open NativeAttachingBinaryProjectiveGroundSections
open Module LinearMap
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

def nativeOriginalOrdinaryMatchingTuple
    {k : Type u} [Field k] {I : Type u} {X₀ : Scheme.{u}} [X₀.Over (Spec (CommRingCat.of k))]
    (M₀ : X₀.Modules) (B : I → Scheme.{u}) [∀ i, (B i).Over (Spec (CommRingCat.of k))]
    (D : ∀ i, (B i).IdealSheafData) (L : ∀ i, (B i).Modules) (d : I → ℕ)
    (r : ∀ i, Γ(M₀,⊤) →ₗ[k] Layer k (d i))
    (eS : ∀ i, Γ(nativePushPullLine (D i).subschemeι (L i),⊤) ≃ₗ[k] Layer k (d i))
    (a : ∀ i, Layer k (d i) ≃ₗ[k] Layer k (d i)) :
    Submodule k (Γ(M₀,⊤) × (∀ i, Γ(L i,⊤))) :=
  multiSeam (fun i => (eS i).symm.toLinearMap.comp ((a i).toLinearMap.comp (r i)))
    (fun i => nativeActualGroundSectionsMap k (nativePushPullLineUnit (D i).subschemeι (L i)))

/-! The single linear step, proved on the actual matching submodules
rather than transporting through a dependent equality to difference
kernels. This private proof is instantiated by the native trace square
below. Both coordinates are retained exactly. -/
private theorem nativeMatchingOfTraceSquares
    {k : Type*} [Field k] {I : Type*} {V : Type*} [AddCommGroup V] [Module k V]
    {A B S T : I → Type*}
    [∀ i, AddCommGroup (A i)] [∀ i, Module k (A i)]
    [∀ i, AddCommGroup (B i)] [∀ i, Module k (B i)]
    [∀ i, AddCommGroup (S i)] [∀ i, Module k (S i)]
    [∀ i, AddCommGroup (T i)] [∀ i, Module k (T i)]
    (r : ∀ i, V →ₗ[k] S i) (s : ∀ i, A i →ₗ[k] S i)
    (r' : ∀ i, V →ₗ[k] T i) (s' : ∀ i, B i →ₗ[k] T i)
    (eB : ∀ i, A i ≃ₗ[k] B i) (eS : ∀ i, S i ≃ₗ[k] T i)
    (hr : ∀ i x, eS i (r i x) = r' i x)
    (hs : ∀ i x, eS i (s i x) = s' i (eB i x)) :
    ∃ E : multiSeam r s ≃ₗ[k] multiSeam r' s',
      ∀ x : multiSeam r s, (E x).val.1 = x.val.1 ∧
        ∀ i, (E x).val.2 i = eB i (x.val.2 i) := by
  let E : multiSeam r s ≃ₗ[k] multiSeam r' s' :=
    { toFun := fun x => by
        refine ⟨(x.val.1,fun i => eB i (x.val.2 i)),?_⟩
        apply (mem_multiSeam r' s' _ _).mpr
        intro i
        have hx := (mem_multiSeam r s _ _).mp x.property i
        exact (hr i x.val.1).symm.trans
          ((congrArg (eS i) hx).trans (hs i (x.val.2 i)))
      invFun := fun x => by
        refine ⟨(x.val.1,fun i => (eB i).symm (x.val.2 i)),?_⟩
        apply (mem_multiSeam r s _ _).mpr
        intro i
        have hx := (mem_multiSeam r' s' _ _).mp x.property i
        apply (eS i).injective
        calc
          _ = r' i x.val.1 := hr i x.val.1
          _ = s' i (x.val.2 i) := hx
          _ = s' i (eB i ((eB i).symm (x.val.2 i))) :=
            (congrArg (s' i) ((eB i).apply_symm_apply (x.val.2 i))).symm
          _ = _ := (hs i _).symm
      left_inv := by
        intro x
        apply Subtype.ext
        apply Prod.ext
        · rfl
        · funext i
          exact (eB i).symm_apply_apply (x.val.2 i)
      right_inv := by
        intro x
        apply Subtype.ext
        apply Prod.ext
        · rfl
        · funext i
          exact (eB i).apply_symm_apply (x.val.2 i)
      map_add' := by
        intro x y
        apply Subtype.ext
        apply Prod.ext
        · rfl
        · funext i
          exact (eB i).map_add (x.val.2 i) (y.val.2 i)
      map_smul' := by
        intro c x
        apply Subtype.ext
        apply Prod.ext
        · rfl
        · funext i
          exact (eB i).map_smul c (x.val.2 i) }
  exact ⟨E,fun x => ⟨rfl,fun i => rfl⟩⟩

theorem actual_native_original_ordinary_matching_tuples
    (k : Type u) [Field k] [Infinite k] {I : Type u} [Fintype I]
    {X₀ : Scheme.{u}} [X₀.Over (Spec (CommRingCat.of k))]
    (M₀ : X₀.Modules) [Module.Finite k Γ(M₀,⊤)]
    (R₀ : I → Scheme.{u}) [∀ i, (R₀ i).Over (Spec (CommRingCat.of k))]
    (j₀ : ∀ i, R₀ i ⟶ X₀) [∀ i, (j₀ i).IsOver (Spec (CommRingCat.of k))]
    (d : I → ℕ) (w₀ : ∀ i, R₀ i ≅ Proj (MvPolynomial.homogeneousSubmodule {a : Option (Fin 2) // a ≠ none} k))
    (hW : ∀ i, (w₀ i).hom ≫ Proj.toSpecCoeff (R := k) (MvPolynomial.homogeneousSubmodule {a : Option (Fin 2) // a ≠ none} k) = (R₀ i ↘ Spec (CommRingCat.of k)))
    (e₀ : ∀ i, (Scheme.Modules.pullback (j₀ i)).obj M₀ ≅
      (Scheme.Modules.pullback (w₀ i).hom).obj (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule {a : Option (Fin 2) // a ≠ none} k) (d i : ℤ)))
    (B E : I → Scheme.{u}) (rB : ∀ i, B i ⟶ Spec (CommRingCat.of k))
    (b : ∀ i, B i ⟶ E i)
    (wP : ∀ i, E i ⟶ Proj (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k))
    (D : ∀ i, (B i).IdealSheafData) (L Lminus : ∀ i, (B i).Modules)
    {C : I → Type u} [∀ i, Fintype (C i)]
    (p : ∀ i, C i → k × k) (n : ∀ i, C i → ℕ)
    (hOrd : ∀ i, OrdinaryCanonicalAttachingDefects k (rB i) (b i) (wP i)
      (D i) (L i) (Lminus i) (Finset.univ : Finset (C i)) (p i) (n i) (d i)) :
    let _ : ∀ i, (B i).Over (Spec (CommRingCat.of k)) := fun i => ⟨rB i⟩
    let rFixed := fun i => nativeFixedOldAttachingLayerMap k (j₀ i) M₀ (d i) (w₀ i) (hW i) (e₀ i)
    ∃ (eR : ∀ i, (D i).subscheme ≅ Proj (MvPolynomial.homogeneousSubmodule {a : Option (Fin 2) // a ≠ none} k))
      (hR : ∀ i, (eR i).hom ≫ Proj.toSpecCoeff (R := k) (MvPolynomial.homogeneousSubmodule {a : Option (Fin 2) // a ≠ none} k) = (D i).subschemeι ≫ rB i)
      (eTrace : ∀ i, (Scheme.Modules.pullback (D i).subschemeι).obj (L i) ≅
        (Scheme.Modules.pullback (eR i).hom).obj (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule {a : Option (Fin 2) // a ≠ none} k) (d i : ℤ)))
      (eB : ∀ i, Γ(L i,⊤) ≃ₗ[k] ker (atSites (n i) (p i) (d i+1))),
      (∀ i, (eR i).hom ≫ projectiveLabelledHyperplane (k := k) (none : Option (Fin 2)) =
        ((D i).subschemeι ≫ b i) ≫ wP i) ∧
      (∀ i, Nonempty (Γ(Lminus i,⊤) ≃ₗ[k] ker (atSites (n i) (p i) (d i))) ∧
        Nonempty (Cohomology (L i) 1 ≃ₗ[k]
          (Targets k (n i) ⧸ range (atSites (n i) (p i) (d i+1))))) ∧
      let eS (i : I) := (nativeAttachingPulledLineCoefficientIso k (rB i) (D i) (L i)
        (d i) (eR i) (hR i) (eTrace i)).trans (nativeRetainedBinaryFormEquiv k (d i)).symm
      (∀ i (x : Γ(L i,⊤)), eS i
        ((nativePushPullLineUnit (D i).subschemeι (L i)).app ⊤ x) =
        topJetTrace (n i) (p i) (d i) (eB i x)) ∧
      ∀ a : ∀ i, Layer k (d i) ≃ₗ[k] Layer k (d i),
        let T := nativeOriginalOrdinaryMatchingTuple M₀ B D L d rFixed eS a
        let P := multiSeam (fun i => (a i).toLinearMap.comp (rFixed i))
          (fun i => topJetTrace (n i) (p i) (d i))
        ∃ E : T ≃ₗ[k] P,
          (∀ x : T, (E x).val.1 = x.val.1 ∧
            ∀ i, (E x).val.2 i = eB i (x.val.2 i)) ∧
          finrank k T = fixedSeamDimension d n p rFixed a := by
  classical
  intro overB rFixed
  let _ : ∀ i, (B i).Over (Spec (CommRingCat.of k)) := overB
  choose eR hR eTrace eB hAll using fun i =>
    actual_native_original_ordinary_inner_exact_trace k (rB i) (b i) (wP i)
      (D i) (L i) (Lminus i) (p i) (n i) (d i) (hOrd i)
  let eS (i : I) := (nativeAttachingPulledLineCoefficientIso k (rB i) (D i) (L i)
    (d i) (eR i) (hR i) (eTrace i)).trans (nativeRetainedBinaryFormEquiv k (d i)).symm
  let s (i : I) := nativeActualGroundSectionsMap k (nativePushPullLineUnit (D i).subschemeι (L i))
  have hVal (i : I) (x : Γ(L i,⊤)) :
      eS i (s i x) = topJetTrace (n i) (p i) (d i) (eB i x) := (hAll i).2.2.2 x
  refine ⟨eR,hR,eTrace,eB,fun i => (hAll i).1,fun i => ⟨(hAll i).2.1,(hAll i).2.2.1⟩,?_,?_⟩
  · exact hVal
  intro a T P
  let f := fun i => (eS i).symm.toLinearMap.comp ((a i).toLinearMap.comp (rFixed i))
  let g := fun i => (a i).toLinearMap.comp (rFixed i)
  let t := fun i => topJetTrace (n i) (p i) (d i)
  have hf (i : I) (x : Γ(M₀,⊤)) : eS i (f i x) = g i x :=
    (eS i).apply_symm_apply (g i x)
  obtain ⟨E,hE⟩ := nativeMatchingOfTraceSquares f s g t eB eS hf hVal
  exact ⟨E,hE,E.finrank_eq⟩

/-- The generic projective identification is genuine: in the exact
canonical line coordinates the binary map used in the tuple equations
is the actual native twisting-sheaf pullback action. -/
theorem actual_native_original_projective_matching_pullback
    (k : Type u) [Field k] [Infinite k] {I : Type u}
    {X₀ : Scheme.{u}} [X₀.Over (Spec (CommRingCat.of k))]
    (M₀ : X₀.Modules) (B : I → Scheme.{u}) [∀ i, (B i).Over (Spec (CommRingCat.of k))]
    (D : ∀ i, (B i).IdealSheafData) (L : ∀ i, (B i).Modules) (d : I → ℕ)
    (r : ∀ i, Γ(M₀,⊤) →ₗ[k] Layer k (d i))
    (eS : ∀ i, Γ(nativePushPullLine (D i).subschemeι (L i),⊤) ≃ₗ[k] Layer k (d i))
    (g : I → ((k × k) ≃ₗ[k] (k × k))) :
    let _ : (Proj (MvPolynomial.homogeneousSubmodule {a : Option (Fin 2) // a ≠ none} k)).Over (Spec (CommRingCat.of k)) := ⟨Proj.toSpecCoeff (R := k) (MvPolynomial.homogeneousSubmodule {a : Option (Fin 2) // a ≠ none} k)⟩
    let E (i : I) := (nativeRetainedBinaryFormEquiv k (d i)).trans
      (actualNativeAttachingHomogeneousGroundSections k (d i))
    nativeOriginalOrdinaryMatchingTuple M₀ B D L d r eS
      (fun i => actualRetainedProjectiveBinaryAction k (g i) (d i)) =
    multiSeam
      (fun i => ((eS i).trans (E i)).symm.toLinearMap.comp
        ((actualRetainedProjectiveGroundTwistAction k (g i) (d i)).toLinearMap.comp
          ((E i).toLinearMap.comp (r i))))
      (fun i => nativeActualGroundSectionsMap k (nativePushPullLineUnit (D i).subschemeι (L i))) := by
  intro overP E
  let _ : (Proj (MvPolynomial.homogeneousSubmodule {a : Option (Fin 2) // a ≠ none} k)).Over (Spec (CommRingCat.of k)) := overP
  unfold nativeOriginalOrdinaryMatchingTuple
  apply congrArg (fun f => multiSeam f
    (fun i => nativeActualGroundSectionsMap k (nativePushPullLineUnit (D i).subschemeι (L i))))
  funext i
  apply LinearMap.ext
  intro x
  rfl

end
end BiranII.NativeOriginalOrdinaryMatchingTuples
