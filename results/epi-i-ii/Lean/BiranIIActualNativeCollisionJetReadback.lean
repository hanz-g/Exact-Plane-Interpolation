import BiranIINativeGlobalAffineFrameMarkedEvaluation
import BiranIINativeEtaleMarkedQuotientFinite
import BiranIIFatPoints
import Mathlib.Tactic.FinCases

/-! At a genuine marked point of the same affine chart, the actual
native fat-section kernel on an arbitrary subspace of global sections
is the original chart power of the residue ideal. The target has the
literal jet length, including zero order. -/
namespace BiranII.NativeOriginalCollisionJetReadback
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules Module LinearMap
open BiranII.NativeGlobalAffineFrameMarkedEvaluation BiranII.NativeClosedLineDiagram
open BiranII.NativePushforwardGlobalSectionsCokernel
open BiranII.NativeEtaleMarkedQuotientFinite EPIOneMarkedRees
open EPIPaperI.CriticalNativeUnitPullbackStructural
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_collision_marked_jet_readback
    (k A : Type u) [Field k] [CommRing A] [Algebra k A]
    {Y : Scheme.{u}} [Y.Over (Spec (CommRingCat.of k))]
    (v : Spec (CommRingCat.of A) ⟶ Y) [IsOpenImmersion v]
    (hv : v ≫ (Y ↘ Spec (CommRingCat.of k)) =
      Spec.map (CommRingCat.ofHom (algebraMap k A)))
    (M : Y.Modules) (e : (pullback v).obj M ≅ nativeUnit (Spec (CommRingCat.of A)))
    (φ : MvPolynomial (Fin 2) k →ₐ[k] A) (hφ : φ.toRingHom.Etale)
    (m : Spec (CommRingCat.of k) ⟶ Y) [IsClosedImmersion m]
    (q : A →ₐ[k] k) (hm : Spec.map (CommRingCat.ofHom q.toRingHom) ≫ v = m)
    (n : ℕ) (V : Submodule k Γ(M,⊤)) :
    let C : V →ₗ[k] A := (nativeActualGlobalAffineFrameCoefficientMap k A v hv M e).comp V.subtype
    let J := (m.ker^n).subschemeι
    let D := (nativeActualGroundSectionsMap k (nativePushPullLineUnit J M)).comp V.subtype
    ker D = fatAt (_root_.id : (A →ₐ[k] k) → A →ₐ[k] k) C q n ∧
      Module.Finite k Γ(nativePushPullLine J M,⊤) ∧
      finrank k Γ(nativePushPullLine J M,⊤) = tri n := by
  intro C J D
  obtain ⟨E,hE⟩ := actual_native_global_affine_frame_marked_evaluation k A v hv M e m q hm n
  have hK : ker D = fatAt (_root_.id : (A →ₐ[k] k) → A →ₐ[k] k) C q n := by
    ext s
    rw [LinearMap.mem_ker]
    change (nativePushPullLineUnit J M).app ⊤ s.val = 0 ↔
      nativeActualGlobalAffineFrameCoefficientMap k A v hv M e s.val ∈
        (RingHom.ker q.toRingHom)^n
    constructor
    · intro h
      exact Ideal.Quotient.eq_zero_iff_mem.mp
        ((hE s.val).symm.trans ((congrArg E h).trans (map_zero E)))
    · intro h
      apply E.injective
      exact (hE s.val).trans ((Ideal.Quotient.eq_zero_iff_mem.mpr h).trans (map_zero E).symm)
  let p : k × k := (q (φ (MvPolynomial.X 0)),q (φ (MvPolynomial.X 1)))
  have hp : q.toRingHom.comp φ.toRingHom = MvPolynomial.eval (markCoordinate p) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change q (φ (MvPolynomial.C c)) = MvPolynomial.eval (markCoordinate p) (MvPolynomial.C c)
      rw [MvPolynomial.algHom_C,q.commutes,Algebra.algebraMap_self_apply,MvPolynomial.eval_C]
    · intro b
      change q (φ (MvPolynomial.X b)) = MvPolynomial.eval (markCoordinate p) (MvPolynomial.X b)
      rw [MvPolynomial.eval_X]
      fin_cases b <;> rfl
  obtain ⟨hF,hLen⟩ := actual_native_etale_marked_quotient_exact_length k A φ hφ q p hp n
  let _ : Module.Finite k (A ⧸ (RingHom.ker q.toRingHom)^n) := hF
  exact ⟨hK,Module.Finite.equiv E.symm,E.finrank_eq.trans hLen⟩

end
end BiranII.NativeOriginalCollisionJetReadback
