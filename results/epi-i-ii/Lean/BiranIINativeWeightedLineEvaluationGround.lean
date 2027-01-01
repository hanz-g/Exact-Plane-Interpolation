import BiranIINativeFiniteWeightedLineEvaluation

/-! The ground action on the actual evaluation cokernels is induced
by the genuine chosen morphism X→Spec k. Restriction of scalars uses
that very hom, on both quotient modules, not a coefficient field
identified solely through an abstract vector-space dimension. -/
namespace BiranII.NativeWeightedLineEvaluationGround
open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules EPI.ActualOpenDualFrame
open BiranII.NativeClosedLineDiagram BiranII.NativeClosedLineEvaluationCRT
open BiranII.NativeFiniteWeightedLineEvaluation
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u v

abbrev nativeActualGroundCoeff {k : Type u} [CommRing k] {X : Scheme.{u}}
    (r : X ⟶ Spec (CommRingCat.of k)) : k →+* Γ(X,⊤) :=
  r.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom

abbrev nativeClosedEvalCokernelType {X : Scheme.{u}} (K : X.IdealSheafData) (M : X.Modules) :=
  Γ(nativePushPullLine K.subschemeι M,⊤) ⧸
    LinearMap.range ((nativePushPullLineUnit K.subschemeι M).val.app (op ⊤)).hom

abbrev nativeTupleEvalCokernelType {X : Scheme.{u}} {ι : Type v}
    (s : Finset ι) (J : ι → X.IdealSheafData) (n : ι → ℕ) (M : X.Modules) :=
  (∀ a : s, Γ(nativePushPullLine (J a.val ^ n a.val).subschemeι M,⊤)) ⧸
    LinearMap.range (nativeClosedLineTupleEvaluation (fun a : s => J a.val ^ n a.val) M ⊤)

def NativeWeightedEvalGroundComparison {k : Type u} [CommRing k] {X : Scheme.{u}}
    (r : X ⟶ Spec (CommRingCat.of k)) {ι : Type v} (s : Finset ι)
    (J : ι → X.IdealSheafData) (n : ι → ℕ) (K : X.IdealSheafData) (M : X.Modules) : Prop :=
  let A := nativeClosedEvalCokernelType K M
  let B := nativeTupleEvalCokernelType s J n M
  let _ : Module k A := Module.compHom A (nativeActualGroundCoeff r)
  let _ : Module k B := Module.compHom B (nativeActualGroundCoeff r)
  Nonempty (A ≃ₗ[k] B)

theorem actual_native_finite_weighted_eval_ground_comparison
    {k : Type u} [CommRing k] {X : Scheme.{u}} (r : X ⟶ Spec (CommRingCat.of k))
    {ι : Type v} (s : Finset ι) (J : ι → X.IdealSheafData) (n : ι → ℕ)
    (K : X.IdealSheafData) (hK : K = ∏ a ∈ s, J a ^ n a)
    (hd : Pairwise (fun a b => Disjoint ((J a).support : Set ↥X) ((J b).support : Set ↥X)))
    (M : X.Modules) (hM : HasNativeCofinalFrames M) :
    NativeWeightedEvalGroundComparison r s J n K M := by
  let A := nativeClosedEvalCokernelType K M
  let B := nativeTupleEvalCokernelType s J n M
  let θ := nativeActualGroundCoeff r
  let _ : Module k A := Module.compHom A θ
  let _ : Module k B := Module.compHom B θ
  let E : A ≃ₗ[Γ(X,⊤)] B := actualNativeFiniteWeightedLineEvaluationCokernel s J n K hK hd M hM
  change Nonempty (A ≃ₗ[k] B)
  exact ⟨{ toEquiv := E.toEquiv
           map_add' := E.map_add
           map_smul' := fun c x => E.map_smul (θ c) x }⟩

end
end BiranII.NativeWeightedLineEvaluationGround
