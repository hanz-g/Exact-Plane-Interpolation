import BiranIINativeActualMarkedTaylorKernel
import BiranIINativeSelectedAffineGroundChart
import BiranIINativeSelectedAffineMarkCoefficient
import BiranIINativeSelectedMarkGroundCoefficientComposition

/-! Actual original framed affine chart data determine one finite
Taylor matrix before the ground change. For every genuine field
extension Cartesian fibre and its actual ordered closed marks in
those charts, no further coefficient hypotheses are needed: the
matrix kernel is the actual native selected weighted evaluation
kernel, using the literal chart app maps and literal marked powers. -/
namespace BiranII.OriginalNativeMarkedTaylorEvaluation
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules EPI.ActualOpenDualFrame
open EPI.ActualAffineOpenSpecRingRead
open BiranII.NativeSelectedAffineGroundChart BiranII.NativeSelectedAffineMarkCoefficient
open BiranII.NativeSelectedMarkGroundCoefficientComposition
open BiranII.NativeActualMarkedTaylorKernel BiranII.NativeUniversalTaylorJetMatrix
open BiranII.NativeAffineMarkParameterRing BiranII.NativeWeightedLineKernel
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u
theorem actual_original_native_marked_taylor_evaluation
    {k F : Type u} [Field k] [Field F] [Algebra k F]
    {X Y : Scheme.{u}} [X.Over (Spec (CommRingCat.of k))] [Y.Over (Spec (CommRingCat.of F))]
    [CompactSpace X] [IsSeparated (X ↘ Spec (CommRingCat.of k))]
    (g : Y ⟶ X) (H : IsPullback g (Y ↘ Spec (CommRingCat.of F)) (X ↘ Spec (CommRingCat.of k))
      (Spec.map (CommRingCat.ofHom (algebraMap k F))))
    (D₀ : X.Modules) (hD₀ : HasNativeCofinalFrames D₀)
    {ι J : Type u} [Fintype ι] [DecidableEq ι] [Fintype J]
    (b : Module.Basis J k Γ(D₀,⊤))
    (A : ι → CommAlgCat.{u} k)
    (v : ∀ i, Spec (CommRingCat.of (A i)) ⟶ X) [∀ i, IsOpenImmersion (v i)]
    (hv : ∀ i, v i ≫ (X ↘ Spec (CommRingCat.of k)) =
      Spec.map (CommRingCat.ofHom (algebraMap k (A i))))
    (φ : ∀ i, MvPolynomial (Fin 2) k →+* A i) (hφ : ∀ i, (φ i).Etale)
    (hφK : ∀ i c, φ i (MvPolynomial.C c) = algebraMap k (A i) c)
    (e : ∀ i, SheafOfModules.unit (v i).opensRange.toScheme.ringCatSheaf ≅
      D₀.restrict (v i).opensRange.ι)
    (c₀ : ∀ i, J → Γ(X,(v i).opensRange))
    (hFrame : ∀ i j, c₀ i j • EPI.ActualOpenModuleFrame.ambientCompatibleFrameSection D₀ (v i).opensRange (e i) =
      D₀.presheaf.map (v i).opensRange.leTop.op (b j))
    (m : ι → (Spec (CommRingCat.of F) ⟶ Y)) [∀ i, IsClosedImmersion (m i)]
    (hm : ∀ i, m i ≫ (Y ↘ Spec (CommRingCat.of F)) = 𝟙 _)
    (q : ∀ i, A i →ₐ[k] F)
    (hMark : ∀ i, m i ≫ g = Spec.map (CommRingCat.ofHom (q i).toRingHom) ≫ v i)
    (w : ι → ℕ) :
    let U (i : ι) := (v i).opensRange
    let ht (i : ι) : (⊤ : (Spec (CommRingCat.of (A i))).Opens) ≤ (v i) ⁻¹ᵁ U i := by
      intro z _
      exact (Scheme.Hom.mem_preimage (v i)).mpr (Scheme.Hom.mem_opensRange.mpr ⟨z,rfl⟩)
    let eA (i : ι) := actualAffineOpenSpecRead (v i) (U i) rfl (ht i)
    let T := nativeGroundWeightedTupleEval F (Finset.univ : Finset ι)
      (fun i => (m i).ker) w ((Scheme.Modules.pullback g).obj D₀)
    let M := (universalTaylorJetMatrix A φ hφ w (fun i j => eA i (c₀ i j))).map (parameterPoint A q).toRingHom
    Nonempty (LinearMap.ker M.mulVecLin ≃ₗ[F] LinearMap.ker T) := by
  classical
  intro U ht eA T M
  let V (i : ι) := g ⁻¹ᵁ U i
  let _ : IsAffineHom g := MorphismProperty.of_isPullback (P := @IsAffineHom) H.flip inferInstance
  have hU (i : ι) : IsAffineOpen (U i) := isAffineOpen_opensRange (v i)
  have hV (i : ι) : IsAffineOpen (V i) := (hU i).preimage g
  let _ : ∀ i, Algebra F Γ(Y,V i) :=
    fun i => ((Y.baseRingToStructurePresheaf F).app (op (V i))).hom.toAlgebra
  let B (i : ι) : CommAlgCat.{u} F := CommAlgCat.of F Γ(Y,V i)
  let a (i : ι) : A i →+* B i := (g.app (U i)).hom.comp (eA i).symm.toRingHom
  let φ₀ (i : ι) : MvPolynomial (Fin 2) k →ₐ[k] A i :=
    { toRingHom := φ i, commutes' := fun c => hφK i c }
  have hChart (i : ι) : ∃ ψ : MvPolynomial (Fin 2) F →ₐ[F] B i,
      ψ.toRingHom.Etale ∧
      (a i).comp (φ i) = ψ.toRingHom.comp (MvPolynomial.map (algebraMap k F)) ∧
      (∀ c, ψ (MvPolynomial.C c) = algebraMap F (B i) c) ∧
      (∀ z : Γ(X,U i), a i (eA i z) = (g.app (U i)).hom z) :=
    actual_native_selected_affine_ground_chart g H (v i) (hv i) (U i) rfl (ht i) (hU i)
      (φ₀ i) (hφ i)
  choose ψ hψ hComp hConst hMap using hChart
  have hTopM (i : ι) : (⊤ : (Spec (CommRingCat.of F)).Opens) ≤ (m i) ⁻¹ᵁ V i := by
    intro z _
    apply (Scheme.Hom.mem_preimage (m i)).mpr
    apply (Scheme.Hom.mem_preimage g).mpr
    have h := congrArg (fun f : Spec (CommRingCat.of F) ⟶ X => f z) (hMark i)
    simp only [Scheme.Hom.comp_apply] at h
    rw [h]
    exact Scheme.Hom.mem_opensRange.mpr ⟨Spec.map (CommRingCat.ofHom (q i).toRingHom) z,rfl⟩
  let r (i : ι) : B i →+* F := (Scheme.ΓSpecIso (CommRingCat.of F)).hom.hom.comp
    ((m i).appLE (V i) ⊤ (hTopM i)).hom
  have hRead (i : ι) : (((m i).ker^w i).sections (V i) = (RingHom.ker (r i))^w i) ∧
      ((((m i).ker^w i).support : Set Y) ⊆ (V i : Set Y)) ∧
      ∀ c : F, r i (algebraMap F (B i) c) = c :=
    actual_native_selected_affine_mark_coefficient (m i) (hm i) ⟨V i,hV i⟩ (hTopM i) (w i)
  have hq (i : ι) : (r i).comp (a i) = (q i).toRingHom :=
    actual_selected_mark_ground_affine_coefficient_composition g (v i) (U i) rfl (ht i)
      (m i) (hTopM i) (q i).toRingHom (hMark i)
  let p (i : ι) : F × F := (r i (ψ i (MvPolynomial.X 0)),r i (ψ i (MvPolynomial.X 1)))
  have hp (i : ι) : (r i).comp (ψ i).toRingHom = MvPolynomial.eval (EPIOneMarkedRees.markCoordinate (p i)) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change r i (ψ i (MvPolynomial.C c)) = MvPolynomial.eval (EPIOneMarkedRees.markCoordinate (p i)) (MvPolynomial.C c)
      rw [hConst i,(hRead i).2.2,MvPolynomial.eval_C]
    · intro j
      rw [RingHom.comp_apply,MvPolynomial.eval_X]
      fin_cases j <;> rfl
  exact actual_native_marked_taylor_kernel g D₀ hD₀ H b U e hV c₀ hFrame A B eA
    (fun _ => RingEquiv.refl _) φ hφ (fun i => (ψ i).toRingHom) hψ a hComp hConst
    (fun i z => (hMap i z).symm) (fun _ _ => rfl) m w r p hp q hq
    (fun i => (hRead i).2.1) (fun i z => by
      rw [(hRead i).1]
      simp only [RingEquiv.refl_apply])
end
end BiranII.OriginalNativeMarkedTaylorEvaluation
