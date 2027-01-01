import EPIPaperICommonNestedStalkPull094

/-! I 2.6. Exactness after dualizing with projective stalk quotients. -/

namespace EPI.Incidence.PlaneMotion
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MonoidalCategory MonoidalClosed
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualNormalConnecting EPI.ExtRow
open EPI.Incidence.NormalDirections.Tangent EPI.Incidence.NormalDirections.Nested
open CategoryTheory.Limits
open scoped AlgebraicGeometry Classical
universe u
variable {X Y : Scheme.{u}} {A B C : X.Modules}

section
/-! Paper I, Proposition 2.6. Transposes and split monomorphisms on stalks. -/
abbrev transposeMap (f : A ⟶ B) : functional B ⟶ functional A :=
  (pre f).app (𝟙_ X.Modules)

theorem pre_value (f : A ⟶ B) (U : X.Opens)
    (v : Γ(functional B,U)) (t : Γ(A,U)) :
    NormalDirections.Tangent.value A ((transposeMap f).app U v) t = NormalDirections.Tangent.value B v (f.app U t) := by
  have e := pre_evaluate f
  let z := tmulRight A v t
  have h := ConcreteCategory.congr_hom (congrArg (fun u => u.app U) e) z
  change (evaluate A).app U ((A ◁ transposeMap f).app U z) =
    (evaluate B).app U ((f ▷ functional B).app U z) at h
  unfold NormalDirections.Tangent.value
  exact (congrArg ((evaluate A).app U).hom
    (whiskerLeft_app_tmulRight A (transposeMap f) v t).symm).trans <|
      h.trans (congrArg ((evaluate B).app U).hom (whiskerRight_app_tmulRight A f v t))

theorem transpose_stalk [A.IsFinitePresentation] [B.IsFinitePresentation] (f : A ⟶ B)
    (x : X) (v : (functional B).presheaf.stalk x) (t : A.presheaf.stalk x) :
    dualAt A x ((transposeMap f).stalkₗ x v) t = dualAt B x v (f.stalkₗ x t) := by
  obtain ⟨U,h,a,b,rfl,rfl⟩ := pair_representatives (functional B) A x v t
  rw [Hom.stalkₗ_germ,Hom.stalkₗ_germ,dualAt_germ,dualAt_germ,pre_value]

theorem transpose_epi [A.IsFinitePresentation] [B.IsFinitePresentation] (f : A ⟶ B)
    (split : ∀ x : X, ∃ r : B.presheaf.stalk x →ₗ[X.presheaf.stalk x] A.presheaf.stalk x,
      r.comp (f.stalkₗ x) = LinearMap.id) :
    Epi (transposeMap f) := by
  apply epi_of_stalk
  intro x v
  obtain ⟨r,hr⟩ := split x
  obtain ⟨w,hw⟩ := (dualAt B x).surjective ((dualAt A x v).comp r)
  refine ⟨w,(dualAt A x).injective ?_⟩
  ext t
  rw [transpose_stalk,hw,LinearMap.comp_apply]
  exact congrArg (dualAt A x v) (LinearMap.congr_fun hr t)
end

section
/-! Paper I, Proposition 2.6. Dualize any stalkwise split locally finitely presented row. -/
variable (P : ExtRow A B)

theorem pre_zero : transposeMap P.p ≫ transposeMap P.i = 0 := by
  apply uncurry_injective
  unfold transposeMap
  have t := pre_evaluate P.p
  unfold NormalDirections.Tangent.evaluate at t
  rw [uncurry_pre_app,uncurry_eq,t,← Category.assoc,← comp_whiskerRight,P.w]
  simp [uncurry_eq]

theorem pre_mono : Mono (transposeMap P.p) := by
  constructor
  intro V a b e
  have h := congrArg uncurry e
  unfold transposeMap at h
  rw [uncurry_pre_app,uncurry_pre_app] at h
  have : Epi P.p := P.short.epi_g
  have : Epi (P.p ▷ V) := inferInstanceAs (Epi ((tensorRight V).map P.p))
  exact uncurry_injective ((cancel_epi _).mp h)

theorem pre_kernel (k : C ⟶ functional P.E) (hk : k ≫ transposeMap P.i = 0) :
    ∃ l : C ⟶ functional B, l ≫ transposeMap P.p = k := by
  have u := P.short.exact.map_of_epi_of_preservesCokernel (tensorRight C)
    P.short.epi_g inferInstance
  have : Epi P.p := P.short.epi_g
  have : Epi (P.sc.map (tensorRight C)).g := inferInstanceAs (Epi ((tensorRight C).map P.p))
  have v : P.i ▷ C ≫ uncurry k = 0 := by
    have e := congrArg uncurry hk
    unfold transposeMap at e
    rw [uncurry_pre_app] at e
    exact e.trans (by simp [uncurry_eq])
  obtain ⟨g,t⟩ := u.desc' _ v
  refine ⟨curry g,uncurry_injective ?_⟩
  unfold transposeMap
  rw [uncurry_pre_app,uncurry_curry]
  exact t

/-- Dualization is exact for every row with stalkwise projective quotient
and finitely presented subobject and middle term. -/
theorem dual_row [A.IsFinitePresentation] [P.E.IsFinitePresentation]
    [∀ x : X, Module.Projective (X.presheaf.stalk x) (B.presheaf.stalk x)] :
    (ShortComplex.mk _ _ (pre_zero P)).ShortExact := by
  have := pre_mono P
  refine ShortComplex.ShortExact.mk' (ShortComplex.exact_of_f_is_kernel _ ?_) this
    (transpose_epi P.i (projective_split P))
  exact KernelFork.IsLimit.ofι' _ (pre_zero P)
    (fun k h => ⟨(pre_kernel P k h).choose,(pre_kernel P k h).choose_spec⟩)
end

end
end EPI.Incidence.PlaneMotion
