import EPIPaperICommonNestedRealization094
import EPIModelOfDualFibre
import EPIFibreParameter

/-! I 2.6. The actual square-zero parameter and the restriction of its defining ideal. -/

namespace EPI.Incidence.NormalDirections.Nested
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualNormalConnecting EPI.ExtRow
open EPI.Incidence.NormalDirections.Tangent
open EPI.ExtRow.Thickening
open CategoryTheory.Limits
open scoped AlgebraicGeometry
universe u
variable {X Y Z : Scheme.{u}}

section
/-! Paper I, Proposition 2.6. Multiplication by the actual parameter identifies the direct image with the defining ideal. -/
variable (j : X ⟶ Y)

theorem ideal_zero [IsClosedImmersion j] : j.ker.sheafι ≫ quotient j = 0 := by
  apply Scheme.Modules.hom_ext_of_isAffineOpen
  intro U _
  ext s
  exact (reduction_section j U _).trans
    (j.mem_ker_sections_iff.mp (j.ker.sheafι_app_mem U s))

theorem ideal_short [IsClosedImmersion j] :
    (ShortComplex.mk j.ker.sheafι (quotient j) (ideal_zero j)).ShortExact := by
  refine ShortComplex.ShortExact.mk' ?_ (inferInstanceAs (Mono j.ker.sheafι)) (reduce_epi j)
  apply ShortComplex.exact_of_isBasis_sectionsFunctor _ Y.isBasis_affineOpens
  intro U _
  rw [ShortComplex.moduleCat_exact_iff]
  intro s hs
  have t : s ∈ j.ker.sections U :=
    j.mem_ker_sections_iff.mpr ((reduction_section j U s).symm.trans hs)
  exact ⟨j.ker.sectionMk s t,j.ker.sheafι_app_sectionMk s t⟩

variable [IsClosedImmersion j] {x : Γ(Y,⊤)} (T : Thickening x (central j))
  (p : T.p = quotient j)

include p in
theorem ideal_parameter :
    ∃ e : central j ≅ j.ker.sheaf, e.hom ≫ j.ker.sheafι = T.i := by
  have w : T.i ≫ quotient j = 0 := by rw [← p,T.w]
  have z : j.ker.sheafι ≫ T.p = 0 := by rw [p,ideal_zero]
  obtain ⟨a,ha⟩ := KernelFork.IsLimit.lift' (ideal_short j).fIsKernel T.i w
  obtain ⟨b,hb⟩ := KernelFork.IsLimit.lift' T.short.fIsKernel j.ker.sheafι z
  change central j ⟶ j.ker.sheaf at a
  change j.ker.sheaf ⟶ central j at b
  have hm : Mono T.i := T.short.mono_f
  change a ≫ j.ker.sheafι = T.i at ha
  change b ≫ T.i = j.ker.sheafι at hb
  refine ⟨⟨a,b,?_,?_⟩,ha⟩
  · apply (cancel_mono T.i).mp
    rw [Category.assoc,hb,ha,Category.id_comp]
  apply (cancel_mono j.ker.sheafι).mp
  exact (Category.assoc b a j.ker.sheafι).trans ((congrArg (b ≫ ·) ha).trans
    (hb.trans (Category.id_comp _).symm))
end

section
/-! Paper I, Proposition 2.6. A square-zero thickening canonically trivializes its conormal line by its own parameter. -/
variable (j : X ⟶ Y) (x : Γ(Y,⊤))

/-- The generator upstairs is sent to multiplication by x, and the
chosen trivialization downstairs is obtained by restricting that map. -/
def Induced (t : Parameter j) : Prop :=
  ∃ a : line Y ⟶ j.ker.sheaf, a ≫ j.ker.sheafι = globalSectionsSmul (line Y) x ∧
    t.hom = (pullbackObjUnitIso j).inv ≫ (Scheme.Modules.pullback j).map a

theorem induced_unique {t s : Parameter j} (h : Induced j x t) (k : Induced j x s) : t = s := by
  obtain ⟨a,p,ha⟩ := h
  obtain ⟨b,q,hb⟩ := k
  have e : a = b := (cancel_mono j.ker.sheafι).mp (p.trans q.symm)
  exact Iso.ext (ha.trans ((congrArg (fun z => (pullbackObjUnitIso j).inv ≫
    (Scheme.Modules.pullback j).map z) e).trans hb.symm))

theorem induced_parameter [IsClosedImmersion j]
    (T : Thickening x (central j)) (p : T.p = quotient j) : ∃! t, Induced j x t := by
  obtain ⟨e,he⟩ := ideal_parameter j T p
  have hi : IsIso ((Scheme.Modules.pullback j).map T.p) :=
    coefficient T j (central_zero j T)
  let t : Parameter j := (pullbackObjUnitIso j).symm ≪≫
    asIso ((Scheme.Modules.pullback j).map T.p) ≪≫ (Scheme.Modules.pullback j).mapIso e
  have ht : Induced j x t := by
    refine ⟨T.p ≫ e.hom,?_,?_⟩
    · exact (Category.assoc T.p e.hom j.ker.sheafι).trans
        ((congrArg (T.p ≫ ·) he).trans T.parameter.symm)
    rw [Functor.map_comp]
    rfl
  exact ⟨t,ht,fun _ k => induced_unique j x k ht⟩
end

section
/-! Paper I, Proposition 2.6. Equation (2.2) for the actual flat infinitesimal families without
a trivialization hypothesis. -/
variable (K : Type u) [Field K] [X.Over (Spec (.of K))]
  {π : Y ⟶ Spec (CommRingCat.of (DualNumber K))} [Flat π] {j : X ⟶ Y}
  (h : IsPullback j (X ↘ Spec (.of K)) π (Spec.map (Thickening.reduction K)))

include h in
theorem dual_unique : ∃! t, Induced j (parameterOn K π) t := by
  obtain ⟨a,T,p⟩ := dual_model h
  exact induced_parameter j _ T p

def epsilon : Parameter j := (dual_unique K h).exists.choose

theorem epsilon_induced : Induced j (parameterOn K π) (epsilon K h) :=
  (dual_unique K h).exists.choose_spec

variable {J V : Type*} [Smooth (X ↘ Spec (.of K))]
  (C : J → X.IdealSheafData) (d : ∀ a, (C a).IsEffectiveCartier)
  (zero : ∀ a, Subsingleton (Cohomology (normal (C a)) 0))
  (W : V → Scheme.{u}) [∀ v, (W v).Over (Spec (.of K))]
  [∀ v, LocallyOfFinitePresentation (W v ↘ Spec (.of K))]
  (g : ∀ v, W v ⟶ Spec (CommRingCat.of (DualNumber K))) [∀ v, Flat (g v)]
  (f : ∀ v, X ⟶ W v) [∀ v, (f v).IsOver (Spec (.of K))]
  (sq : ∀ v, IsPullback (f v) (X ↘ Spec (.of K)) (g v) (Spec.map (Thickening.reduction K)))

include d zero in
theorem dual_directions :
    letI : ∀ v, IsClosedImmersion (f v) := fun v => (dual_model (sq v)).1
    (∀ T : ∀ a, conormalRows (C a), ∃ v, ∀ a,
      ∃! e, (curve K (f v) (epsilon K (sq v)) (C a)).Fixed (T a) e) ↔
    Function.Surjective
      (normalArrow K C ∘ (fun v => ksClass K (surface K (f v) (epsilon K (sq v))))) := by
  let : ∀ v, IsClosedImmersion (f v) := fun v => (dual_model (sq v)).1
  exact equation_2_2 K C d zero W f (fun v => epsilon K (sq v))
end

end
end EPI.Incidence.NormalDirections.Nested
