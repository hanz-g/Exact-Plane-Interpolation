import EPIPaperISectionCurveTrace
import EPI.SeamSmoothFiberPair
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Section
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Degree.EulerCharacteristic
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.TensorProduct
import TauCeti.AlgebraicGeometry.Curves.Degree.Power
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic

/-! The actual spatial thickened rational section on a smooth proper
integral curve has length n over its stated ground, using the literal
power of the point ideal and the actual structural map. The original
fast and slow branches use the same specified crossing, not vertical
parameter powers on a horizontal section. -/
namespace EPI.NativeSpatialMarkedCurveLength
noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open Scheme.IdealSheafData Scheme.Modules
open TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology)
open TauCeti.AlgebraicGeometry.LineBundleClass
open scoped AlgebraicGeometry
universe u

theorem actual_native_smooth_curve_rational_section_spatial_length
    (k : Type u) [Field k] {X : Scheme.{u}} [IsIntegral X]
    (r : X ⟶ Spec (.of k)) [IsProper r] [SmoothOfRelativeDimension 1 r]
    (s : Spec (.of k) ⟶ X) (hs : s ≫ r = 𝟙 _) (n : ℕ) :
    let J := s.ker ^ n
    let q := J.subschemeι ≫ r
    let _ : Algebra k Γ(J.subscheme,⊤) :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ q.appTop).hom.toAlgebra
    J.IsEffectiveCartier ∧ IsFinite q ∧
      Module.Finite k Γ(J.subscheme,⊤) ∧
      Module.finrank k Γ(J.subscheme,⊤) = n := by
  let I := s.ker
  let J := I ^ n
  let q := J.subschemeι ≫ r
  let : X.Over (Spec (.of k)) := ⟨r⟩
  have hBase : (X ↘ Spec (.of k)) = r := rfl
  let : IsProper (X ↘ Spec (.of k)) := by
    rw [hBase]
    infer_instance
  let : TauCeti.AlgebraicGeometry.RelativeDimensionLE 1 r :=
    TauCeti.AlgebraicGeometry.relativeDimensionLE_of_smoothOfRelativeDimension 1 r
  let : TauCeti.AlgebraicGeometry.RelativeDimensionLE 1 (X ↘ Spec (.of k)) := by
    rw [hBase]
    infer_instance
  let : FiniteDimensional k (Cohomology (InvertibleSheaf.trivial X).obj 0) :=
    Scheme.Modules.finite_cohomology_of_isProper k (InvertibleSheaf.trivial X).obj 0
  let : FiniteDimensional k (Cohomology (InvertibleSheaf.trivial X).obj 1) :=
    Scheme.Modules.finite_cohomology_of_isProper k (InvertibleSheaf.trivial X).obj 1
  let : IsClosedImmersion s := s.isClosedImmersion_of_comp_eq_id hs
  let : IsIso (I.subschemeι ≫ X ↘ Spec (.of k)) := by
    rw [hBase]
    exact s.isIso_ker_subschemeι_comp hs
  have hI : I.IsEffectiveCartier :=
    (Scheme.Hom.isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension
      (s := s) (f := r) (hs := hs)).isEffectiveCartier
  have hJ : J.IsEffectiveCartier := TauCeti.isEffectiveCartier_pow hI n
  have hFin : IsFinite q := hJ.isFinite_subschemeι_comp
  let : IsFinite q := hFin
  let : IsFinite (J.subschemeι ≫ X ↘ Spec (.of k)) := by
    rw [hBase]
    exact hFin
  let : Algebra k Γ(J.subscheme,⊤) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ q.appTop).hom.toAlgebra
  have hA : hI.toInvertibleSheaf.eulerDegree k = -1 :=
    hI.eulerDegree_toInvertibleSheaf_eq_neg_one_of_isIso k I
  have hdeg : hJ.toInvertibleSheaf.eulerDegree k = -(n : ℤ) := by
    rw [← eulerDegree_mk, mk_toInvertibleSheaf_pow hI n,
      eulerDegree_pow_of_isIntegral, eulerDegree_mk, hA]
    ring
  have hRank : q.finrank (default : Spec (.of k)) = n := by
    have h := hJ.eulerDegree_toInvertibleSheaf k J (default : Spec (.of k))
    change hJ.toInvertibleSheaf.eulerDegree k = -((q.finrank (default : Spec (.of k))) : ℤ) at h
    rw [hdeg] at h
    omega
  have hCoeff : algebraMap k Γ(J.subscheme,⊤) =
      ((Scheme.ΓSpecIso (.of k)).inv ≫ q.appTop).hom := rfl
  have hFinite : Module.Finite k Γ(J.subscheme,⊤) := q.moduleFinite_appTop hCoeff
  change J.IsEffectiveCartier ∧ IsFinite q ∧
    Module.Finite k Γ(J.subscheme,⊤) ∧ Module.finrank k Γ(J.subscheme,⊤) = n
  exact ⟨hJ,inferInstance,hFinite,(q.finrank_eq_finrank_of_field hCoeff default).symm.trans hRank⟩

end
end EPI.NativeSpatialMarkedCurveLength

namespace EPI.Incidence.Coble.SectionCurve
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
open Scheme.IdealSheafData
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.Copies (SpecOf)
open EPI.Incidence.Coble.BlowCenter EPI.Incidence.Coble.BlowBase
open EPI.Incidence.Coble.Bridge EPI.Incidence.Coble.ProjectiveMarks
open EPI.Incidence.Coble.FiberEquation (curve)
open EPI.Incidence.Coble.CurveEuler (curveMap)
open EPI.NativeSpatialMarkedCurveLength
universe u
variable {k : Type u} [Field k]
variable {v : Ten → k × k} {f s : Bin k} {P : Fin 2 → k}

theorem actual_original_crossing_spatial_thickenings
    (hCross : Crossing.One v 67 f 6 s P)
    (hi : IntegralFiber.IntegralPair v f s)
    (hf : SmoothFiber.SmoothProper v 67 f)
    (hs : SmoothFiber.SmoothProper v 6 s) :
    let I := FiberEquation.curve v 67 f
    let J := FiberEquation.curve v 6 s
    ∃ (t : SpecOf k ⟶ general v)
      (pF : SpecOf k ⟶ I.subscheme) (pS : SpecOf k ⟶ J.subscheme),
      t ≫ down (coordsOf v) = markedPoint P ∧
      I ⊔ J = t.ker ∧
      pF ≫ I.subschemeι = t ∧ pS ≫ J.subschemeι = t ∧
      pF ≫ curveMap v 67 f = 𝟙 _ ∧ pS ≫ curveMap v 6 s = 𝟙 _ ∧
      ∀ n : ℕ,
        (J ^ n).comap I.subschemeι = pF.ker ^ n ∧
        (I ^ n).comap J.subschemeι = pS.ker ^ n ∧
        (let B := pF.ker ^ n
         let q := B.subschemeι ≫ curveMap v 67 f
         let _ : Algebra k Γ(B.subscheme,⊤) :=
           ((Scheme.ΓSpecIso (.of k)).inv ≫ q.appTop).hom.toAlgebra
         B.IsEffectiveCartier ∧ IsFinite q ∧ Module.Finite k Γ(B.subscheme,⊤) ∧
           Module.finrank k Γ(B.subscheme,⊤) = n) ∧
        (let B := pS.ker ^ n
         let q := B.subschemeι ≫ curveMap v 6 s
         let _ : Algebra k Γ(B.subscheme,⊤) :=
           ((Scheme.ΓSpecIso (.of k)).inv ≫ q.appTop).hom.toAlgebra
         B.IsEffectiveCartier ∧ IsFinite q ∧ Module.Finite k Γ(B.subscheme,⊤) ∧
           Module.finrank k Γ(B.subscheme,⊤) = n) := by
  let I := FiberEquation.curve v 67 f
  let J := FiberEquation.curve v 6 s
  obtain ⟨t,_,hPlane,hGround,hSum,_⟩ := hCross
  have hSum' : J ⊔ I = t.ker := (sup_comm J I).trans hSum
  obtain ⟨pF,hF,hTraceF⟩ := trace_section hSum'
  obtain ⟨pS,hS,hTraceS⟩ := trace_section hSum
  have hGF : pF ≫ curveMap v 67 f = 𝟙 _ := by
    change pF ≫ I.subschemeι ≫ BlowCenter.family (coordsOf v) = _
    rw [← Category.assoc,hF,hGround]
  have hGS : pS ≫ curveMap v 6 s = 𝟙 _ := by
    change pS ≫ J.subschemeι ≫ BlowCenter.family (coordsOf v) = _
    rw [← Category.assoc,hS,hGround]
  let : IsIntegral I.subscheme := hi.1
  let : IsIntegral J.subscheme := hi.2
  let : SmoothOfRelativeDimension 1 (curveMap v 67 f) := hf.1
  let : SmoothOfRelativeDimension 1 (curveMap v 6 s) := hs.1
  let : IsProper (curveMap v 67 f) := hf.2
  let : IsProper (curveMap v 6 s) := hs.2
  refine ⟨t,pF,pS,hPlane,hSum,hF,hS,hGF,hGS,?_⟩
  intro n
  refine ⟨?_,?_,?_,?_⟩
  · rw [comap_pow,hTraceF]
  · rw [comap_pow,hTraceS]
  · exact actual_native_smooth_curve_rational_section_spatial_length k
      (curveMap v 67 f) pF hGF n
  · exact actual_native_smooth_curve_rational_section_spatial_length k
      (curveMap v 6 s) pS hGS n

end
end EPI.Incidence.Coble.SectionCurve
