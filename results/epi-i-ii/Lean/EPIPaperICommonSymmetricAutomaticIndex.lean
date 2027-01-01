import EPIPaperICommonSymmetricDeformingPairs

/-! Euler characteristic and point lengths give the exact dimension allowance for any pole line -/

/-! A three-term rank bound which does not require the boundary to be onto -/
namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
universe u v
open CategoryTheory AlgebraicGeometry TopologicalSpace
open Scheme.Modules IsLocalRing
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open scoped AlgebraicGeometry Polynomial
variable {K : Type u} [Field K] {X Y : Scheme.{u}}
open Hartogs
attribute [local instance] Hartogs.over openAlgebra globalSectionsBaseModule
attribute [local instance 2100] Field.toCommRing
open Filter
variable {ι : Type v}

variable {A B C D : Type u} [AddCommGroup A] [AddCommGroup B]
  [AddCommGroup C] [AddCommGroup D] [Module K A] [Module K B] [Module K C] [Module K D]
open Module


theorem euler_upper (i : A →ₗ[K] B) (p : B →ₗ[K] C) (δ : C →ₗ[K] D)
    (a : Function.Injective i) (b : Function.Exact i p) (c : Function.Exact p δ)
    [Module.Finite K B] [Module.Finite K D] :
    Module.Finite K C ∧ finrank K C + finrank K A ≤ finrank K B + finrank K D := by
  let _ : Module.Finite K C := c.moduleFinite
  have r := p.finrank_range_add_finrank_ker
  have s := δ.finrank_range_add_finrank_ker
  rw [LinearMap.exact_iff.mp b,LinearMap.finrank_range_of_inj a] at r
  rw [LinearMap.exact_iff.mp c] at s
  have x := Submodule.finrank_le (LinearMap.range δ)
  exact ⟨inferInstance,by omega⟩

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame

namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
open TauCeti.SymmetricAlgebra (homogeneousSubmodule)
universe u v

open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti EPI.NativeSymmetricLineSheaf EPI.NativeSymmetricLineQuotient
open EPI.NativeSymmetricLineGlobalFilteredDivision
open scoped TensorProduct AlgebraicGeometry
variable {X : Scheme.{u}} {V W T : X.Modules}
variable {U O : X.Opens} {m : ℕ}

open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open TopologicalSpace
open CategoryTheory.Limits
open Branch Scheme.IdealSheafData IsLocalRing
variable {K : Type u} [Field K] [X.Over (Spec (.of K))] {J : X.IdealSheafData}
attribute [local instance] openAlgebra
open Filter
variable (P : J.IsEffectiveCartier)
open Hartogs
variable {Y : Scheme.{u}} (g : Y ⟶ X)
attribute [local instance] globalSectionsBaseModule
variable {B : Type u} [AddCommGroup B] [Module K B]
open Module
open EPI.NativeMatchedPoleFirstOrder
variable {M : InvertibleSheaf X}
  (R : EPI.ExtRow (SheafOfModules.unit X.ringCatSheaf) M.obj)
  (I : X.IdealSheafData) (o : Spec (.of K) ⟶ X)
open TauCeti.AlgebraicGeometry
attribute [local instance 2100] Field.toCommRing
open EPI.NativeProjectedClosedJet EPI.NativeClosedBundleSectionKernel
variable {A : X.Modules}
  (D : EPI.ExtRow A T) (b c : V ⟶ T)
open Lift (first)


section
/-! The pole matching target has at most the expected dimension, even for a special pole line -/
open TauCeti.AlgebraicGeometry.Scheme.Modules


theorem row_bound (i : A ⟶ V) (r : V ⟶ T) {z : i ≫ r = 0}
    (h : (ShortComplex.mk i r z).ShortExact)
    [Module.Finite K (Cohomology V 0)] [Module.Finite K (Cohomology A 1)] :
    Module.Finite K Γ(T,⊤) ∧
    finrank K Γ(T,⊤) + finrank K (Cohomology A 0) ≤
      finrank K Γ(V,⊤) + finrank K (Cohomology A 1) := by
  let p := cohomologyMapBaseLinear K X r 0
  let a := cohomologyMapBaseLinear K X i 0
  let u := cohomologyδBaseLinear K X h 0 1 rfl
  let _ : Mono i := h.mono_f
  have b : Function.Injective a := cohomologyMap_injective i
  have e : Function.Exact a p := exact_cohomologyMap_cohomologyMap h 0
  have g : Function.Exact p u := exact_cohomologyMapBaseLinear_cohomologyδBaseLinear K X h 0
  obtain ⟨m,l⟩ := euler_upper a p u b e g
  rw [(cohomologyZeroBaseLinearEquiv K X T).finrank_eq,
    (cohomologyZeroBaseLinearEquiv K X V).finrank_eq] at l
  exact ⟨Module.Finite.equiv (cohomologyZeroBaseLinearEquiv K X T),l⟩
end

section
/-! Every line has exactly n values on the actual n-th infinitesimal neighbourhood -/
open TauCeti.AlgebraicGeometry.Scheme.Modules


open EPI.NativeSpatialPointLineExtension EPI.NativeSpatialMarkedCurveLength
variable [IsIntegral X] [IsProper (X ↘ Spec (.of K))]
  [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]

theorem count_line_jet (h : o ≫ (X ↘ Spec (.of K)) = 𝟙 _)
    (n : ℕ) (hn : n ≠ 0) (r : I = o.ker ^ n) (L : InvertibleSheaf X) :
    let _ : I.subscheme.Over (Spec (.of K)) := ⟨I.subschemeι ≫ (X ↘ Spec (.of K))⟩
    Module.Finite K (jetTarget I L.obj) ∧ finrank K (jetTarget I L.obj) = n := by
  subst I
  intro _
  let I := o.ker ^ n
  let _ : IsClosedImmersion o := o.isClosedImmersion_of_comp_eq_id h
  let S := ShortComplex.mk (biprod.inl : L.obj ⟶ L.obj ⊞ L.obj) biprod.snd biprod.inl_snd
  have s : S.Splitting :=
    ⟨biprod.fst,biprod.inr,biprod.inl_fst,biprod.inr_snd,biprod.total⟩
  let _ : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X S.X₁ := L.property
  let _ : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X S.X₃ := L.property
  obtain ⟨_,⟨e⟩,_⟩ := actual_native_spatial_point_power_line_extension_split K o n hn S s.shortExact
  let _ : Algebra K Γ(I.subscheme,⊤) := (baseRingToGlobalSections K I.subscheme).toAlgebra
  obtain ⟨_,_,m,d⟩ := actual_native_smooth_curve_rational_section_spatial_length
    K (X ↘ Spec (.of K)) o h n
  let _ : Module.Finite K Γ(I.subscheme,⊤) := m
  let t : Γ(I.subscheme,⊤) ≃ₗ[Γ(I.subscheme,⊤)] (jetTarget I L.obj) :=
    ((sectionsFunctor (⊤ : I.subscheme.Opens)).mapIso e).toLinearEquiv
  let l : Γ(I.subscheme,⊤) ≃ₗ[K] (jetTarget I L.obj) :=
    { toEquiv := t.toEquiv
      map_add' := t.map_add
      map_smul' := fun a x => t.map_smul (baseRingToGlobalSections K I.subscheme a) x }
  exact ⟨Module.Finite.equiv l,l.finrank_eq.symm.trans d⟩
end

section
/-! The number of matching equations is controlled by the Euler characteristic of the twisted subline -/
open TauCeti.AlgebraicGeometry.Scheme.Modules


theorem matching_target_bound [IsProper (X ↘ Spec (.of K))]
    [l : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X (D.E ⊗ J.sheaf)]
    [a : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X (A ⊗ J.sheaf)]
    (h : eulerCharBelow K X (A ⊗ J.sheaf) 2 = -2) (r : J.IsEffectiveCartier) :
    Module.Finite K Γ(D.E ⊗ J.sheaf,⊤) ∧ Module.Finite K Γ(T ⊗ J.sheaf,⊤) ∧
      finrank K Γ(T ⊗ J.sheaf,⊤) ≤ finrank K Γ(D.E ⊗ J.sheaf,⊤) + 2 := by
  let _ := twist_equiv r
  let F := tensorRight J.sheaf
  let _ : Module.Finite K (Cohomology (A ⊗ J.sheaf) 1) :=
    Scheme.Modules.finite_cohomology_of_isProper K (show InvertibleSheaf X from ⟨_,a⟩).obj 1
  let _ : Module.Finite K (Cohomology (D.E ⊗ J.sheaf) 0) :=
    Scheme.Modules.finite_cohomology_of_isProper K (show InvertibleSheaf X from ⟨_,l⟩).obj 0
  have s : (D.sc.map F).ShortExact := D.short.map_of_exact F
  obtain ⟨n,z⟩ := row_bound (K:=K) (D.i ▷ J.sheaf) (D.p ▷ J.sheaf)
    (z:=(D.sc.map F).zero) s
  rw [eulerCharBelow_two] at h
  exact ⟨Module.Finite.equiv (cohomologyZeroBaseLinearEquiv K X _),n,by omega⟩
end

section
/-! Numerical contributions of the two line terms at a rational test point -/
open TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Coble.CurveEuler
variable [IsIntegral X] [IsProper (X ↘ Spec (.of K))]
  [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]


theorem unit_twist_chi (h : o ≫ (X ↘ Spec (.of K)) = 𝟙 _)
    (u : HasGenus (X ↘ Spec (.of K)) 2) :
    eulerCharBelow K X ((𝟙_ X.Modules) ⊗ o.ker.sheaf) 2 = -2 := by
  obtain ⟨m,n⟩ := u
  let _ : FiniteDimensional K (Cohomology (InvertibleSheaf.trivial X).obj 1) := m
  let _ : RelativeDimensionLE 1 (X ↘ Spec (.of K)) := relativeDimensionLE_of_smoothOfRelativeDimension 1 _
  let _ : FiniteDimensional K (Cohomology (InvertibleSheaf.trivial X).obj 0) :=
    Scheme.Modules.finite_cohomology_of_isProper K _ _
  have w := eulerCharBelow_trivial_eq_one_sub_genus K (s:=o) h
  have t := w.trans (congrArg (fun i : ℕ => 1 - (i : ℤ)) n)
  obtain ⟨Z,d⟩ : ∃ Z : o.ker.IsEffectiveCartier, Z.toInvertibleSheaf.eulerDegree K = -1 := by
    simpa only [pow_one,Nat.cast_one] using point_power_degree o h 1
  rw [InvertibleSheaf.eulerDegree] at d
  rw [eulerCharBelow_congr K (λ_ o.ker.sheaf) 2]
  change eulerCharBelow K X o.ker.sheaf 2 -
    eulerCharBelow K X (InvertibleSheaf.trivial X).obj 2 = -1 at d
  omega
end

section
/-! Imposing a zero on a bundle costs at most the number of fibre coordinates -/
open TauCeti.AlgebraicGeometry.Scheme.Modules


theorem twist_lower (J : X.IdealSheafData) [J.subscheme.Over (Spec (.of K))]
    [J.subschemeι.IsOver (Spec (.of K))]
    (d : Scheme.Modules.isFiniteLocallyFree X V) [Module.Finite K Γ(V,⊤)]
    [Module.Finite K Γ((Scheme.Modules.pullback J.subschemeι).obj V,⊤)] :
    finrank K Γ(V ⊗ J.sheaf,⊤) + finrank K Γ((Scheme.Modules.pullback J.subschemeι).obj V,⊤)
      ≥ finrank K Γ(V,⊤) := by
  let F : FiniteLocallyFreeSheaf X := ⟨V,d⟩
  let i := linear K (includeIdeal V J)
  let p := restrictSections (K:=K) J.subschemeι V
  have hi : Function.Injective i := idealApp_injective J F
  have k : Function.Exact i p := by
    intro s
    refine (actual_native_closed_bundle_section_kernel J F s).trans ⟨fun x => x.exists,?_⟩
    rintro ⟨x,rfl⟩
    exact ⟨x,rfl,fun _ h => hi h⟩
  have u := p.finrank_range_add_finrank_ker
  rw [LinearMap.exact_iff.mp k,LinearMap.finrank_range_of_inj hi] at u
  have z := Submodule.finrank_le (LinearMap.range p)
  omega
end

section
/-! Three marked values and two point values balance the dimensions of the free line coordinates -/
variable (K J)
  [I.subscheme.Over (Spec (.of K))] [J.subscheme.Over (Spec (.of K))]


theorem matching_size
    [Module.Finite K Γ(D.E ⊗ J.sheaf,⊤)] [Module.Finite K Γ(V ⊗ J.sheaf,⊤)]
    [Module.Finite K Γ(T ⊗ J.sheaf,⊤)] [Module.Finite K (jetTarget I V)]
    [Module.Finite K (jetTarget J (D.E ⊗ J.sheaf))]
    [Module.Finite K (jetTarget J (V ⊗ J.sheaf))]
    (e : finrank K Γ(T ⊗ J.sheaf,⊤) ≤ finrank K Γ(D.E ⊗ J.sheaf,⊤) + 2)
    (m : 7 ≤ finrank K Γ(V ⊗ J.sheaf,⊤))
    (z : finrank K (jetTarget I V) = 3)
    (x : finrank K (jetTarget J (D.E ⊗ J.sheaf)) = 1)
    (y : finrank K (jetTarget J (V ⊗ J.sheaf)) = 1) :
    MatchingIndex K J I D V := by
  refine ⟨inferInstance,inferInstance,inferInstance,?_⟩
  unfold pairSections
  rw [finrank_prod,finrank_prod,finrank_prod]
  omega
end

section
/-! A degree-nine quotient on the genus-two curve retains at least seven sections after a point twist -/
open TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Coble.CurveEuler
variable [IsIntegral X] [IsProper (X ↘ Spec (.of K))]
  [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]


theorem quotient_after_point (h : o ≫ (X ↘ Spec (.of K)) = 𝟙 _)
    (u : HasGenus (X ↘ Spec (.of K)) 2) (d : M.eulerDegree K = 9) :
    Module.Finite K Γ(M.obj ⊗ o.ker.sheaf,⊤) ∧ 7 ≤ finrank K Γ(M.obj ⊗ o.ker.sheaf,⊤) := by
  let _ := TauCeti.geometricallyConnected_of_section h
  let _ : Smooth (X ↘ Spec (.of K)) := SmoothOfRelativeDimension.smooth 1 _
  obtain ⟨_,g⟩ := u
  obtain ⟨C,t⟩ := point_power_degree o h 3
  obtain ⟨_,m,_,_⟩ := SectionCurve.actual_degree_nine_threeP_quotient_line_eval K M d g _ C t
  let J := o.ker
  let _ : J.subscheme.Over (Spec (.of K)) := ⟨J.subschemeι ≫ (X ↘ Spec (.of K))⟩
  let _ : J.subschemeι.IsOver (Spec (.of K)) := ⟨rfl⟩
  let _ : Module.Finite K Γ(M.obj,⊤) := Module.finite_of_finrank_pos (by rw [m]; decide)
  obtain ⟨fin,r⟩ := count_line_jet J o h 1 (by decide) (pow_one _).symm M
  let _ : Module.Finite K (jetTarget J M.obj) := fin
  have e := twist_lower (K:=K) (V:=M.obj) J ((InvertibleSheaf.toFiniteLocallyFree X).obj M).property
  change finrank K Γ(M.obj ⊗ J.sheaf,⊤) + finrank K (jetTarget J M.obj) ≥ finrank K Γ(M.obj,⊤) at e
  rw [m,r] at e
  have a : 7 ≤ finrank K Γ(M.obj ⊗ J.sheaf,⊤) := by omega
  exact ⟨Module.finite_of_finrank_pos (lt_of_lt_of_le (by decide : 0 < 7) a),a⟩
end

section
/-! The dimension condition is automatic on the degree-nine genus-two curve -/
open TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Coble.CurveEuler
variable [IsIntegral X] [IsProper (X ↘ Spec (.of K))]
  [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]
variable (p : Spec (.of K) ⟶ X)
  (E : EPI.ExtRow (SheafOfModules.unit X.ringCatSheaf) T)
  [hl : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X E.E]
  (u v : M.obj ⟶ T)


theorem matching_index (h : o ≫ (X ↘ Spec (.of K)) = 𝟙 _)
    (hp : p ≫ (X ↘ Spec (.of K)) = 𝟙 _)
    (g : HasGenus (X ↘ Spec (.of K)) 2) (d : M.eulerDegree K = 9) :
    let J := o.ker
    let I := p.ker^3
    let _ : J.subscheme.Over (Spec (.of K)) := ⟨J.subschemeι ≫ (X ↘ Spec (.of K))⟩
    let _ : I.subscheme.Over (Spec (.of K)) := ⟨I.subschemeι ≫ (X ↘ Spec (.of K))⟩
    MatchingIndex K J I E M.obj := by
  intro J I _ _
  have r := (Scheme.Hom.isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension
    (s:=o) (f:=X ↘ Spec (.of K)) (hs:=h)).isEffectiveCartier
  let L : InvertibleSheaf X := ⟨E.E,hl⟩
  let _ : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X (E.E ⊗ J.sheaf) :=
    (lineOnTwist L r).property
  let _ : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X
      (SheafOfModules.unit X.ringCatSheaf ⊗ J.sheaf) :=
    (lineOnTwist ⟨_,TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_unit X⟩ r).property
  obtain ⟨f,z,n⟩ := matching_target_bound (K:=K) (J:=J) E (unit_twist_chi o h g) r
  obtain ⟨w,a⟩ := quotient_after_point (M:=M) o h g d
  obtain ⟨i,b⟩ := count_line_jet I p hp 3 (by decide) rfl M
  obtain ⟨j,x⟩ := count_line_jet J o h 1 (by decide) (pow_one _).symm (lineOnTwist L r)
  obtain ⟨k,y⟩ := count_line_jet J o h 1 (by decide) (pow_one _).symm (lineOnTwist M r)
  let _ : Module.Finite K Γ(E.E ⊗ J.sheaf,⊤) := f
  let _ : Module.Finite K Γ(T ⊗ J.sheaf,⊤) := z
  let _ : Module.Finite K Γ(M.obj ⊗ J.sheaf,⊤) := w
  let _ : Module.Finite K (jetTarget I M.obj) := i
  let _ : Module.Finite K (jetTarget J (E.E ⊗ J.sheaf)) := j
  let _ : Module.Finite K (jetTarget J (M.obj ⊗ J.sheaf)) := k
  exact matching_size (V:=M.obj) K J I E n a b x y
end

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
