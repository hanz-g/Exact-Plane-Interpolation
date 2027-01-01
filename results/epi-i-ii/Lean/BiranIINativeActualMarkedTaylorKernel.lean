import BiranIINativeScalarPulledGlobalBasis
import BiranIINativeUniversalTaylorMatrixKernel
import BiranIINativeWeightedLineKernel
import Mathlib.LinearAlgebra.Matrix.Rank

/-! The universal Taylor matrix, after evaluating the actual ordered
affine parameters, has kernel equal to the native simultaneous
marked closed evaluation of the same pulled D₀. The explicit
coefficient comparison premises concern the actual chosen affine
maps and marked ideals; they are not a substitute for them. -/
namespace BiranII.NativeActualMarkedTaylorKernel
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme.Modules EPI.ActualOpenDualFrame EPI.ActualNativePullbackSections
open BiranII.NativeScalarPulledGlobalBasis BiranII.NativeSelectedPulledMarkedCoefficient
open BiranII.NativeUniversalTaylorMatrixKernel BiranII.NativeUniversalTaylorJetMatrix
open BiranII.NativeAffineMarkParameterRing BiranII.NativeWeightedLineKernel
open scoped AlgebraicGeometry BigOperators TensorProduct
set_option autoImplicit false
noncomputable section
universe u
theorem actual_native_marked_taylor_kernel
    {k F : Type u} [Field k] [Field F] [Algebra k F]
    {X Y : Scheme.{u}} [X.Over (Spec (CommRingCat.of k))] [Y.Over (Spec (CommRingCat.of F))]
    [CompactSpace X] [IsSeparated (X ↘ Spec (CommRingCat.of k))]
    (g : Y ⟶ X) (D₀ : X.Modules) (hD₀ : HasNativeCofinalFrames D₀)
    (H : IsPullback g (Y ↘ Spec (CommRingCat.of F)) (X ↘ Spec (CommRingCat.of k))
      (Spec.map (CommRingCat.ofHom (algebraMap k F))))
    {ι J : Type u} [Fintype ι] [DecidableEq ι] [Fintype J]
    (b : Module.Basis J k Γ(D₀,⊤))
    (U : ι → X.Opens)
    (e : ∀ i, SheafOfModules.unit (U i).toScheme.ringCatSheaf ≅ D₀.restrict (U i).ι)
    (hV : ∀ i, IsAffineOpen (g ⁻¹ᵁ U i))
    (c₀ : ∀ i, J → Γ(X,U i))
    (hFrame : ∀ i j, c₀ i j • EPI.ActualOpenModuleFrame.ambientCompatibleFrameSection D₀ (U i) (e i) =
      D₀.presheaf.map (U i).leTop.op (b j))
    (A : ι → CommAlgCat.{u} k) (B : ι → CommAlgCat.{u} F)
    (eA : ∀ i, Γ(X,U i) ≃+* A i) (eB : ∀ i, Γ(Y,g ⁻¹ᵁ U i) ≃+* B i)
    (φ : ∀ i, MvPolynomial (Fin 2) k →+* A i) (hφ : ∀ i, (φ i).Etale)
    (φF : ∀ i, MvPolynomial (Fin 2) F →+* B i) (hφF : ∀ i, (φF i).Etale)
    (a : ∀ i, A i →+* B i)
    (hφa : ∀ i, (a i).comp (φ i) = (φF i).comp (MvPolynomial.map (algebraMap k F)))
    (hConst : ∀ i c, φF i (MvPolynomial.C c) = algebraMap F (B i) c)
    (hMap : ∀ i z, eB i ((g.app (U i)).hom z) = a i (eA i z))
    (hGround : ∀ i c, eB i ((Y.baseRingToStructurePresheaf F).app (op (g ⁻¹ᵁ U i)) c) =
      algebraMap F (B i) c)
    (m : ι → (Spec (CommRingCat.of F) ⟶ Y)) (w : ι → ℕ)
    (r : ∀ i, B i →+* F) (p : ι → F × F)
    (hp : ∀ i, (r i).comp (φF i) = MvPolynomial.eval (EPIOneMarkedRees.markCoordinate (p i)))
    (q : ∀ i, A i →ₐ[k] F) (hq : ∀ i, (r i).comp (a i) = (q i).toRingHom)
    (hSupp : ∀ i, ((((m i).ker ^ w i).support : Set Y)) ⊆ ((g ⁻¹ᵁ U i) : Set Y))
    (hIdeal : ∀ i z, z ∈ ((m i).ker ^ w i).sections (g ⁻¹ᵁ U i) ↔
      eB i z ∈ (RingHom.ker (r i))^w i) :
    let T := nativeGroundWeightedTupleEval F (Finset.univ : Finset ι)
      (fun i => (m i).ker) w ((Scheme.Modules.pullback g).obj D₀)
    let M := (universalTaylorJetMatrix A φ hφ w (fun i j => eA i (c₀ i j))).map (parameterPoint A q).toRingHom
    Nonempty (LinearMap.ker M.mulVecLin ≃ₗ[F] LinearMap.ker T) := by
  classical
  intro T M
  let N := (Scheme.Modules.pullback g).obj D₀
  obtain ⟨E,hE⟩ := actual_native_scalar_pulled_global_basis g D₀ hD₀ H b
  have hRead (i : ι) (x : J → F) :
      actualNativePullSection ((m i).ker ^ w i).subschemeι N ⊤ (E x) = 0 ↔
        (∑ j : J, algebraMap F (B i) (x j) * a i (eA i (c₀ i j))) ∈ (RingHom.ker (r i))^w i := by
    rw [hE x]
    refine (actual_native_selected_pulled_marked_coefficient_kernel g D₀ (U i) (e i)
      ((m i).ker ^ w i) (hV i) (hSupp i) (fun j => b j) (c₀ i) (hFrame i) x).trans ?_
    rw [hIdeal i, map_sum]
    simp_rw [map_mul,hGround,hMap]
  have hz (x : J → F) : T (E x) = 0 ↔ M.mulVecLin x = 0 := by
    change T (E x) = 0 ↔ M.mulVec x = 0
    rw [show M.mulVec x = 0 ↔
      ∀ i, (∑ j : J, algebraMap F (B i) (x j) * a i (eA i (c₀ i j))) ∈ (RingHom.ker (r i))^w i from
      actual_specialized_weighted_taylor_matrix_kernel A B φ hφ φF hφF a hφa hConst r p hp q hq w
        (fun i j => eA i (c₀ i j)) x]
    constructor
    · intro hx i
      apply (hRead i x).mp
      exact congrFun hx (⟨i,Finset.mem_univ i⟩ : (Finset.univ : Finset ι))
    · intro hx
      funext i
      exact (hRead i.val x).mpr (hx i.val)
  let K₀ := LinearMap.ker M.mulVecLin
  let K₁ := LinearMap.ker T
  let f : K₀ →ₗ[F] K₁ :=
    (E.toLinearMap.comp K₀.subtype).codRestrict K₁ fun x =>
      LinearMap.mem_ker.mpr ((hz x.val).mpr (LinearMap.mem_ker.mp x.property))
  have hf : Function.Bijective f := by
    constructor
    · intro x y h
      apply Subtype.ext
      apply E.injective
      exact congrArg (fun z : K₁ => z.val) h
    · intro y
      have hy : M.mulVecLin (E.symm y.val) = 0 := (hz _).mp (by
        rw [E.apply_symm_apply]
        exact LinearMap.mem_ker.mp y.property)
      let x : K₀ := ⟨E.symm y.val,LinearMap.mem_ker.mpr hy⟩
      refine ⟨x,Subtype.ext ?_⟩
      exact E.apply_symm_apply y.val
  exact ⟨LinearEquiv.ofBijective f hf⟩
end
end BiranII.NativeActualMarkedTaylorKernel
