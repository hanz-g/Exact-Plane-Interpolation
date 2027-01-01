import EPIPaperICommonNefUniformCost

/-! I, 9.2. Sharp control of restrictions to integral curves over an arbitrary field. -/

namespace EPI.Incidence.Coble.GeometricNef
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MonoidalCategory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualSiteTensorSection EPI.ActualOpenDualFrame EPI.ActualNormalConnecting
open BiranII.NativeClosedLineDiagram BiranII.NativeIdealLineMultiplication
open BiranII.NativeClosedIdealLineExact
open TauCeti.AlgebraicGeometry (LineBundleClass InvertibleSheaf)
open TauCeti.AlgebraicGeometry.LineBundleClass (mk mk_eq_mk_iff mk_surjective)
open TauCeti.AlgebraicGeometry.Chow
open scoped AlgebraicGeometry
universe u
variable (K : Type u) [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]

section
/-! I, 9.2. Effective multiplication on an integral projective curve. -/
variable [X.IsProjectiveOver K] (d : topologicalKrullDim X ≤ 1)
  {I : X.IdealSheafData} {A : LineBundleClass X}

include d

/-- Twisting by an effective divisor on a projective curve decreases
the first cohomology dimension, including for a singular curve. -/
theorem curve_first_step (c : I.IsEffectiveCartier) (L : InvertibleSheaf X) :
    betti K (mk L) 1 ≤ betti K (mk L * mk c.toInvertibleSheaf) 1 := by
  obtain ⟨z,h⟩ := actual_native_closed_ideal_line_shortExact I L.obj
    (EPI.ExtRow.Thickening.frames_line L)
  have : Module.Finite K (Cohomology (siteTensor L.obj I.sheaf) 1) :=
    finite_cohomology_of_isProper K (L.tensorProduct c.toInvertibleSheaf).obj 1
  have hq : Subsingleton (Cohomology (nativePushPullLine I.subschemeι L.obj) 1) := by
    let _ := overClosed K I
    have : I.subschemeι.IsOver (Spec (.of K)) := ⟨rfl⟩
    have := Scheme.IsProjectiveOver.of_isClosedImmersion K I.subschemeι
    have : Subsingleton (Cohomology (EPI.ActualNormalConnecting.restricted I L.obj) 1) := by
      apply Scheme.Modules.subsingleton_cohomology_of_topologicalKrullDim_lt K
      exact lt_of_le_of_lt (c.topologicalKrullDim_subscheme_le (d:=0) d) (by norm_num)
    exact (I.subschemeι.cohomologyPushforwardBaseLinearEquiv K
      (EPI.ActualNormalConnecting.restricted I L.obj) 1).injective.subsingleton
  rw [← LineBundleClass.mk_tensorProduct,betti_mk,betti_mk]
  apply LinearMap.finrank_le_finrank_of_surjective (f:=cohomologyMapBaseLinear K X (nativeIdealLineMultiplication I L.obj) 1)
  rw [coe_cohomologyMapBaseLinear]
  exact fun y => (exact_cohomologyMap_cohomologyMap h 1 y).mp (hq.elim _ _)

theorem curve_first [IsIntegral X] (h : 0 < betti K A 0) :
    betti K A 1 ≤ betti K (1 : LineBundleClass X) 1 := by
  obtain ⟨I,c,e⟩ := represented K h
  obtain ⟨L,rfl⟩ := mk_surjective A
  simpa only [e,mul_inv_cancel] using curve_first_step K d c L
end

section
/-! I, 9.2. Section bounds with the correct field of constants. -/
variable [X.IsProjectiveOver K] {I : X.IdealSheafData}

/-- The constant is the degree of the field of constants. No smooth
or geometrically irreducible hypothesis is imposed on the curve. -/
theorem curve_sections [IsIntegral X] (d : topologicalKrullDim X ≤ 1)
    (L : InvertibleSheaf X) :
    (Module.finrank K (Cohomology L.obj 0) : ℤ) ≤
      |L.eulerDegree K| + betti K (1 : LineBundleClass X) 0 := by
  by_cases e : betti K (mk L) 0 = 0
  · rw [betti_mk] at e
    rw [e, Nat.cast_zero]
    exact add_nonneg (abs_nonneg _) (Int.natCast_nonneg _)
  have h := curve_first K d (Nat.pos_of_ne_zero e)
  rw [betti_mk,← LineBundleClass.mk_trivial,betti_mk] at h
  rw [← LineBundleClass.mk_trivial,betti_mk]
  have u := le_abs_self (L.eulerDegree K)
  rw [InvertibleSheaf.eulerDegree_def,eulerCharBelow_two,eulerCharBelow_two] at u
  rw [InvertibleSheaf.eulerDegree_def,eulerCharBelow_two,eulerCharBelow_two]
  omega

omit [X.IsProjectiveOver K] in
theorem rank_sections {S : ShortComplex X.Modules} (h : S.ShortExact)
    [Module.Finite K (Cohomology S.X₁ 0)] [Module.Finite K (Cohomology S.X₂ 0)]
    [Module.Finite K (Cohomology S.X₃ 0)] :
    Module.finrank K (Cohomology S.X₂ 0) ≤ Module.finrank K (Cohomology S.X₁ 0) +
      Module.finrank K (Cohomology S.X₃ 0) := by
  let f := cohomologyMapBaseLinear K X S.f 0
  let g := cohomologyMapBaseLinear K X S.g 0
  have eq : LinearMap.ker g = LinearMap.range f := by
    ext y
    exact exact_cohomologyMap_cohomologyMap h 0 y
  have q := LinearMap.finrank_range_add_finrank_ker g
  rw [eq] at q
  have a := LinearMap.finrank_range_le f
  have b := Submodule.finrank_le (LinearMap.range g)
  omega
end

section
/-! I, 9.2. Section cost of restoring an integral component. -/
variable [X.IsProjectiveOver K] {I : X.IdealSheafData}
variable (d : topologicalKrullDim X ≤ 2)

def curveConstants (I : X.IdealSheafData) :=
  let _ := overClosed K I
  betti K (1 : LineBundleClass I.subscheme) 0

include d in
theorem restriction_bound [IsIntegral I.subscheme] (c : I.IsEffectiveCartier)
    (L : InvertibleSheaf X) :
    (Module.finrank K (Cohomology (nativePushPullLine I.subschemeι L.obj) 0) : ℤ) ≤
      |classIntersectionNumber K X (divisor c) (mk L)| + curveConstants K I := by
  let _ := overClosed K I
  let _ : I.subschemeι.IsOver (Spec (.of K)) := ⟨rfl⟩
  have := Scheme.IsProjectiveOver.of_isClosedImmersion K I.subschemeι
  have b := c.topologicalKrullDim_subscheme_le (d:=1) d
  rw [divisor,classIntersectionNumber_inv_mk_toInvertibleSheaf K I c b,
    LineBundleClass.intersectionNumber_def,LineBundleClass.pullback_mk,
    LineBundleClass.eulerDegree_mk]
  have e := I.subschemeι.cohomologyPushforwardBaseLinearEquiv K
    (EPI.ActualNormalConnecting.restricted I L.obj) 0
  rw [e.finrank_eq]
  exact curve_sections K b ((InvertibleSheaf.pullback I.subschemeι).obj L)

include d in
theorem restore_prime [IsIntegral I.subscheme] (c : I.IsEffectiveCartier)
    (B : LineBundleClass X) :
    (betti K B 0 : ℤ) ≤ betti K (B / divisor c) 0 +
      (|classIntersectionNumber K X (divisor c) B| + curveConstants K I) := by
  obtain ⟨L,rfl⟩ := mk_surjective B
  obtain ⟨z,h⟩ := actual_native_closed_ideal_line_shortExact I L.obj
    (EPI.ExtRow.Thickening.frames_line L)
  have a := finite_cohomology_of_isProper K (L.tensorProduct c.toInvertibleSheaf).obj 0
  have b := finite_cohomology_of_isProper K L.obj 0
  have e : Module.Finite K (Cohomology (nativePushPullLine I.subschemeι L.obj) 0) := by
    let _ := overClosed K I
    have : I.subschemeι.IsOver (Spec (.of K)) := ⟨rfl⟩
    have := Scheme.IsProjectiveOver.of_isClosedImmersion K I.subschemeι
    have := finite_cohomology_of_isProper K (EPI.ActualNormalConnecting.restricted I L.obj) 0
    exact Module.Finite.equiv (I.subschemeι.cohomologyPushforwardBaseLinearEquiv K
      (EPI.ActualNormalConnecting.restricted I L.obj) 0).symm
  have p := @rank_sections K _ X _ _ h a b e
  rw [divisor,div_inv_eq_mul,← LineBundleClass.mk_tensorProduct,betti_mk,betti_mk]
  exact le_trans (by exact_mod_cast p) (add_le_add_right (restriction_bound K d c L) _)
end

end
end EPI.Incidence.Coble.GeometricNef
