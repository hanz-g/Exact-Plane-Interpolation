import EPIPaperICommonAdjointPairingConstruction094
import EPIPaperICommonAdjointPairingLift094

/-! II 10.2 and 10.4. The image lies in the determinant kernel. -/

namespace EPI.Incidence.Adjoint
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualNormalConnecting EPI.Incidence.Coble.GeometricNef.Points
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow
open TauCeti.AlgebraicGeometry.LineBundleClass (mk mk_eq_mk_iff mk_surjective)
open scoped AlgebraicGeometry Classical
universe u
variable {X : Scheme.{u}} {K : Type u} [Field K] [X.Over (Spec (.of K))]
open EPI.Incidence.Coble.SectionCurve EPI.Incidence.Coble.GeometricNef
open EPI.ActualSiteTensorSection EPI.ActualOpenDualFrame
open BiranII.NativeClosedLineDiagram BiranII.NativeIdealLineMultiplication
open BiranII.NativeClosedIdealLineExact
open MonoidalCategory CategoryTheory.Limits
open EPI.Incidence.SurfaceTrace
open TauCeti.AlgebraicGeometry.Scheme.CartierDivisor
open Scheme.IdealSheafData TopologicalSpace
open EPI.ExtRow
open MonoidalClosed EPI.Incidence.PlaneMotion
open EPI.Incidence.NormalDirections.Tangent

section
/-! Paper II, Lemmas 10.2 and 10.4. A determinant on the middle term with a specified column. -/
variable (S T : InvertibleSheaf X) (F : ExtRow S.obj T.obj)
  (v : 𝟙_ X.Modules ⟶ F.E)

def alternating : F.E ⟶ T.obj ⊗ F.E :=
  scalarLeft (v ≫ F.p) F.E - F.p ≫ scalarRight v T.obj

theorem alternating_value : v ≫ alternating S T F v = 0 := by
  rw [alternating,Preadditive.comp_sub,← Category.assoc,scalar_pair,sub_self]

theorem alternating_i :
    F.i ≫ alternating S T F v = scalarLeft (v ≫ F.p) S.obj ≫ T.obj ◁ F.i := by
  rw [alternating,Preadditive.comp_sub,← Category.assoc,F.w,zero_comp,sub_zero,scalar_natural]

theorem alternating_p [IsIntegral X] (n : v ≫ F.p ≠ 0) :
    alternating S T F v ≫ T.obj ◁ F.p = 0 := by
  rw [alternating,Preadditive.sub_comp,← scalar_natural,Category.assoc,
    scalar_right,scalar_line T _ n,sub_self]

theorem scalar_nonzero (s : 𝟙_ X.Modules ⟶ T.obj) (n : s ≠ 0) :
    scalarLeft s S.obj ≠ 0 := by
  let U := tensorRight S.obj
  have : U.Faithful := inferInstanceAs S.tensorRightDualEquivalence.inverse.Faithful
  intro h
  have e : U.map s = 0 := (comp_eq_zero_iff_of_epi (λ_ S.obj).inv).mp h
  exact n (U.map_injective (e.trans (U.map_zero _ _).symm))
end

section
/-! Paper II, Lemmas 10.2 and 10.4. The determinant takes values in the tensor of the two lines. -/
variable (S T : InvertibleSheaf X) (F : ExtRow S.obj T.obj)
  (v : 𝟙_ X.Modules ⟶ F.E)
  [IsIntegral X]

theorem determinant_map (n : v ≫ F.p ≠ 0) :
    ∃ r : F.E ⟶ (T ⊗ S).obj, v ≫ r = 0 ∧ F.i ≫ r ≠ 0 := by
  have h := shortExact_map_tensorLeft T.obj F.short
  have : Mono (T.obj ◁ F.i) := h.mono_f
  have := h.mono_f
  obtain ⟨r,e⟩ := h.exact.lift' (alternating S T F v) (alternating_p S T F v n)
  change F.E ⟶ T.obj ⊗ S.obj at r
  change r ≫ T.obj ◁ F.i = alternating S T F v at e
  refine ⟨r,(cancel_mono (T.obj ◁ F.i)).mp ?_,fun z => scalar_nonzero S T _ n ?_⟩
  · rw [Category.assoc,e,alternating_value,zero_comp]
  · apply (cancel_mono (T.obj ◁ F.i)).mp
    rw [← alternating_i,← e,← Category.assoc,z,zero_comp]

omit [IsIntegral X] in
theorem killed_on_quotient {M N R : X.Modules}
    (P : ExtRow M N) (f : P.E ⟶ R) (z : P.i ≫ f = 0)
    (h : Subsingleton (N ⟶ R)) : f = 0 := by
  obtain ⟨g,hg⟩ := P.short.exact.desc' f z
  exact hg.symm.trans (by rw [h.elim g 0,comp_zero])
end

section
/-! Paper II, Lemmas 10.2 and 10.4. The pairing lands in a rank-one kernel. -/
variable [IsIntegral X] {W : LineBundleClass X} (H : Polarization K W)
  (U C S T : InvertibleSheaf X) (P : ExtRow U.obj C.obj) (F : ExtRow S.obj T.obj)
  (e : 𝟙_ X.Modules ≅ U.obj) (hS : mk S = W) (hT : mk T = W * mk C)

include H hS hT e in
theorem rank_one_map (a : P.E ⟶ F.E) (n : (P.i ≫ a) ≫ F.p ≠ 0) :
    ∃ r : F.E ⟶ (T ⊗ S).obj, a ≫ r = 0 ∧ F.i ≫ r ≠ 0 := by
  let v := e.hom ≫ P.i ≫ a
  have m : v ≫ F.p ≠ 0 := by
    unfold v
    rw [Category.assoc]
    exact (comp_eq_zero_iff_of_epi e.hom).not.mpr n
  obtain ⟨r,u,t⟩ := determinant_map S T F v m
  refine ⟨r,killed_on_quotient P _ ?_ ?_,t⟩
  · apply (cancel_epi e.hom).mp
    rw [comp_zero,← Category.assoc P.i,← Category.assoc]
    exact u
  · apply negative_hom H C (T ⊗ S)
    rw [mk_tensor,hT,hS,mul_right_comm W,mul_inv_cancel_right]
    change H.deg (Additive.ofMul W + Additive.ofMul W) < 0
    rw [map_add]
    exact add_neg H.negative H.negative
end

end
end EPI.Incidence.Adjoint
