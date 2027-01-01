import EPIPaperICommonNormalDirectionsNegative093
import EPIThickeningCentralDivisor
import EPINormalCurveDimension

/-! I, 2.6. Ambient and normal cohomology of arbitrary negative curves. -/

namespace EPI.Incidence.NormalDirections
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow
open EPI.ActualNormalConnecting EPI.Incidence.Coble.SectionCurve
open scoped AlgebraicGeometry
universe u
variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
  [X.IsProjectiveOver K] {I : X.IdealSheafData}

section
/-! I, 2.6. The actual isomorphism to normal cohomology for any effective Cartier divisor. -/
open EPI.ActualSiteTensorSection
open EPI.ExtRow.Thickening (frames_line)
open BiranII.NativeClosedLineDiagram BiranII.NativeIdealLineMultiplication
open BiranII.NativeClosedIdealLineExact
variable (K)
omit [X.IsProjectiveOver K]

/-- The line of an arbitrary effective Cartier divisor, without a
chosen equation or an ambient polarization. -/
abbrev divLine (h : I.IsEffectiveCartier) : InvertibleSheaf X :=
  h.toInvertibleSheaf.dual

def normalIso (h : I.IsEffectiveCartier) :
    EPI.ActualNormalConnecting.restricted I (divLine h).obj ≅ normal I :=
  (ObjectProperty.ι _).mapIso (InvertibleSheaf.pullbackDualIso I.subschemeι h.toInvertibleSheaf)

theorem tensor_ideal (h : I.IsEffectiveCartier) :
    Nonempty (siteTensor (divLine h).obj I.sheaf ≅ unitLine X) := by
  have e : LineBundleClass.mk ((divLine h).tensorProduct h.toInvertibleSheaf) = 1 := by
    rw [divLine,LineBundleClass.mk_tensorProduct,← LineBundleClass.inv_mk,inv_mul_cancel]
  exact LineBundleClass.mk_eq_one_iff.mp e

/-- In positive degree the actual map to the normal sheaf is an
isomorphism on a surface with acyclic structure sheaf. -/
theorem normal_isomorphism (a : Acyclic X) (h : I.IsEffectiveCartier) (n : ℕ) :
    Function.Bijective (toNormal K I (divLine h).obj (normalIso h) (n+1)) := by
  obtain ⟨t⟩ := tensor_ideal h
  exact (cohomologyBaseLinearEquivOfIso K (normalIso h) (n+1)).bijective.comp
    (EPI.ActualNormalConnecting.bijective K a I _ (frames_line (divLine h)) t n)

def normalHOne (a : Acyclic X) (h : I.IsEffectiveCartier) :
    Cohomology (divLine h).obj 1 ≃ₗ[K] Cohomology (normal I) 1 :=
  LinearEquiv.ofBijective _ (normal_isomorphism K a h 0)

theorem normalHOne_apply (a : Acyclic X) (h : I.IsEffectiveCartier)
    (x : Cohomology (divLine h).obj 1) :
    normalHOne K a h x = toNormal K I (divLine h).obj (normalIso h) 1 x := rfl
end

section
/-! I, 2.6. The ambient section is unique up to scaling. -/
open EPI.ActualSiteTensorSection
open EPI.ExtRow.Thickening (frames_line)
open BiranII.NativeClosedLineDiagram BiranII.NativeIdealLineMultiplication
open BiranII.NativeClosedIdealLineExact
variable (K)

omit [X.IsProjectiveOver K] in
theorem rank_left_of_no_sections (S : ShortComplex X.Modules)
    (w : S.ShortExact) (a : Subsingleton (Cohomology S.X₃ 0)) :
    Module.finrank K (Cohomology S.X₂ 0) = Module.finrank K (Cohomology S.X₁ 0) := by
  let e := cohomologyMapBaseLinear K X S.f 0
  have b : Function.Bijective e := by
    unfold e
    rw [coe_cohomologyMapBaseLinear]
    have := w.mono_f
    exact ⟨cohomologyMap_injective S.f,
      fun t => (exact_cohomologyMap_cohomologyMap w 0 t).mp (a.elim _ _)⟩
  exact (LinearEquiv.ofBijective e b).finrank_eq.symm

theorem rank_divisor [GeometricallyIntegral (X ↘ Spec (.of K))]
    (h : I.IsEffectiveCartier) (v : Subsingleton (Cohomology (normal I) 0)) :
    Module.finrank K (Cohomology (divLine h).obj 0) = 1 := by
  let M := (divLine h).obj
  obtain ⟨e,w⟩ := actual_native_closed_ideal_line_shortExact I M (frames_line (divLine h))
  let S := ShortComplex.mk (nativeIdealLineMultiplication I M)
    (nativePushPullLineUnit I.subschemeι M) e
  have : Subsingleton (Cohomology (EPI.ActualNormalConnecting.restricted I M) 0) :=
    (Scheme.Modules.subsingleton_cohomology_congr (normalIso h) 0).mpr v
  let _ : I.subschemeι.IsOver (Spec (.of K)) := ⟨rfl⟩
  let p := I.subschemeι.cohomologyPushforwardBaseLinearEquiv K (EPI.ActualNormalConnecting.restricted I M) 0
  have z := rank_left_of_no_sections K S w p.injective.subsingleton
  obtain ⟨b⟩ := tensor_ideal h
  let q : S.X₁ ≅ (InvertibleSheaf.trivial X).obj :=
    b ≪≫ (TauCeti.SheafOfModules.freePUnitIsoUnit _).symm
  exact z.trans ((cohomologyBaseLinearEquivOfIso K q 0).finrank_eq.trans
    (finrank_cohomology_zero_trivial_eq_one_of_geometricallyIntegral K))
end

section
/-! I, 2.6. Cohomology of the test line in all degrees. -/
variable [GeometricallyIntegral (X ↘ Spec (.of K))]
  [IsIntegral I.subscheme] [SmoothOfRelativeDimension 1 (I.subscheme ↘ Spec (.of K))]
  [GeometricallyIntegral (I.subscheme ↘ Spec (.of K))]

/-- The three cohomology calculations for the section test. In
particular, the equality for the obstruction space uses the actual
restriction map to the normal line. -/
theorem section_cohomology (a : Acyclic X) (dimension : topologicalKrullDim X ≤ 2)
    (h : I.IsEffectiveCartier)
    (z : classIntersectionNumber K X (divisor h) (divisor h) < 0) :
    Module.finrank K (Cohomology (divLine h).obj 0) = 1 ∧
    Function.Bijective (toNormal K I (divLine h).obj (normalIso h) 1) ∧
    (Module.finrank K (Cohomology (divLine h).obj 1) : ℤ) =
      (Module.finrank K (Cohomology (InvertibleSheaf.trivial I.subscheme).obj 1) : ℤ) -
        1 - classIntersectionNumber K X (divisor h) (divisor h) ∧
    ∀ n : ℕ, Subsingleton (Cohomology (divLine h).obj (n+2)) := by
  refine ⟨rank_divisor K h (negative_normal h z),normal_isomorphism K a h 0,?_,?_⟩
  · rw [(normalHOne K a h).finrank_eq]
    exact normal_dimension h z
  · intro n
    have t := normal_higher K dimension h (EPI.ExtRow.Thickening.frames_line (divLine h)) (normalIso h) n
    exact (normal_isomorphism K a h (n+1)).injective.subsingleton
end

section
/-! I, 2.6. An arbitrary negative Cartier curve enters the geometric extension construction. -/
variable [GeometricallyIntegral (X ↘ Spec (.of K))]
  [IsIntegral I.subscheme] [SmoothOfRelativeDimension 1 (I.subscheme ↘ Spec (.of K))]
  [GeometricallyIntegral (I.subscheme ↘ Spec (.of K))]
variable [IsIntegral X]

/-- Retain the given closed subscheme, including its scheme structure,
as the zero locus of the distinguished section in the deformation model. -/
theorem realize_curve (a : Acyclic X) (dimension : topologicalKrullDim X ≤ 2)
    (h : I.IsEffectiveCartier)
    (z : classIntersectionNumber K X (divisor h) (divisor h) < 0) :
    ∃ C : Realized K (divLine h).obj, C.ideal = I := by
  let L := divLine h
  have e : LineBundleClass.mk h.toInvertibleSheaf = (LineBundleClass.mk L)⁻¹ := by
    rw [show L = h.toInvertibleSheaf.dual from rfl,← LineBundleClass.inv_mk,inv_inv]
  obtain ⟨s,u,p⟩ := (L.exists_ne_zero_zeroIdealSheaf_eq_iff I).mpr ⟨h,e⟩
  let b := EPI.ExtRow.Thickening.frames_line L
  have w : cut b s = I := p
  have m : Module.finrank K Γ(L.obj,⊤) = 1 := by
    rw [← finrank_cohomology_zero_eq_finrank_globalSections]
    exact (section_cohomology a dimension h z).1
  have c := (EPI.ActualNormalConnecting.divisor b u).1
  obtain ⟨r⟩ := normal_iso b u
  exact ⟨⟨b,s,u,m,c,r,rigid_normal K a b m u,toNormal_bijective K a b u r,
    normal_higher K dimension c b r⟩,w⟩
end

end
end EPI.Incidence.NormalDirections
