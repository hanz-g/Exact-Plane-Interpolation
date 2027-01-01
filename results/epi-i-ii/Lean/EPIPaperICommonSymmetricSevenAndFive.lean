import EPIPaperICommonSymmetricJetAndPencil
import EPIPaperIEulerGenus
import EPIPaperICommonSymmetricRanksOnKernels

/-! A single double-point test forces seven and five sections, and excludes splitting -/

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
open TauCeti.AlgebraicGeometry.Scheme.Modules
variable {L : X.Modules} {A C D : Type u}
    [AddCommGroup A] [Module K A] [AddCommGroup C] [Module K C]
    [AddCommGroup D] [Module K D]

section
/-! Two rank computations for a row with surjective connecting homomorphism -/
theorem count_middle
    (i : A →ₗ[K] B) (p : B →ₗ[K] C) (δ : C →ₗ[K] D)
    (a : Function.Injective i) (b : Function.Exact i p)
    (c : Function.Exact p δ) (d : Function.Surjective δ)
    [Module.Finite K A] [Module.Finite K C] :
    finrank K B + finrank K D = finrank K A + finrank K C := by
  let _ : Module.Finite K B := b.moduleFinite
  have u := p.finrank_range_add_finrank_ker
  have v := δ.finrank_range_add_finrank_ker
  rw [LinearMap.exact_iff.mp b,LinearMap.finrank_range_of_inj a] at u
  rw [LinearMap.exact_iff.mp c,LinearMap.range_eq_top.mpr d,finrank_top] at v
  omega

theorem count_twist (J : X.IdealSheafData) [J.subscheme.Over (Spec (.of K))]
    [J.subschemeι.IsOver (Spec (.of K))]
    (d : Scheme.Modules.isFiniteLocallyFree X V) [Module.Finite K Γ(V,⊤)]
    (t : Function.Surjective (J.subschemeι.pullbackSectionsLE V ⊤ ⊤ J.subschemeι.preimage_top.ge)) :
    finrank K Γ(V ⊗ J.sheaf,⊤) + finrank K Γ((Scheme.Modules.pullback J.subschemeι).obj V,⊤)
      = finrank K Γ(V,⊤) := by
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
  have r : Function.Surjective p := t
  rw [LinearMap.exact_iff.mp k,LinearMap.finrank_range_of_inj hi,LinearMap.range_eq_top.mpr r,
    finrank_top,add_comm] at u
  exact u
end

section
/-! Surjectivity on the marked observables already determines the middle term -/
theorem count_observed_row (A : X.Modules) (E : EPI.ExtRow A W)
    (a : Function.Surjective (EPI.NativeProjectedFixedObstruction.map K I E))
    [Module.Finite K (Cohomology A 0)] [Module.Finite K (Cohomology W 0)] :
    finrank K Γ(E.E,⊤) + finrank K (Cohomology A 1) =
      finrank K (Cohomology A 0) + finrank K Γ(W,⊤) := by
  let i := cohomologyMapBaseLinear K X E.i 0
  let p := cohomologyMapBaseLinear K X E.p 0
  let δ := cohomologyδBaseLinear K X E.short 0 1 rfl
  have b : Function.Injective i := cohomologyMap_injective E.i
  have c : Function.Exact i p := exact_cohomologyMap_cohomologyMap E.short 0
  have d : Function.Exact p δ := exact_cohomologyMapBaseLinear_cohomologyδBaseLinear K X E.short 0
  have f : Function.Surjective δ := by
    intro t
    obtain ⟨y,u⟩ := a t
    exact ⟨cohomologyMapBaseLinear K X (includeIdeal W I) 0
      ((cohomologyZeroBaseLinearEquiv K X (W ⊗ I.sheaf)).symm y),u⟩
  rw [← (cohomologyZeroBaseLinearEquiv K X W).finrank_eq,
    ← (cohomologyZeroBaseLinearEquiv K X E.E).finrank_eq]
  exact count_middle i p δ b c d f
end

section
/-! The section count before imposing the pole is forced by the projected observation -/
open EPI.Incidence.Coble.CurveEuler
variable [IsIntegral X] [IsProper (X ↘ Spec (.of K))]
  [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]
  [GeometricallyConnected (X ↘ Spec (.of K))]

omit [IsIntegral X] in
theorem seven_of_observation (f : Function.Surjective (EPI.NativeProjectedFixedObstruction.map K I R))
    (e : M.eulerDegree K = 9) (u : HasGenus (X ↘ Spec (.of K)) 2)
    (D : I.IsEffectiveCartier) (t : D.toInvertibleSheaf.eulerDegree K = -3) :
    let _ : Module K Γ(R.E,⊤) := globalSectionsBaseModule K X R.E
    finrank K Γ(R.E,⊤) = 7 := by
  intro _
  let _ : Smooth (X ↘ Spec (.of K)) := SmoothOfRelativeDimension.smooth 1 _
  let U : X.Modules := SheafOfModules.unit X.ringCatSheaf
  let _ : Module K (Cohomology U 0) := Scheme.Modules.cohomologyBaseModule K X U 0
  let _ : Module K (Cohomology U 1) := Scheme.Modules.cohomologyBaseModule K X U 1
  obtain ⟨_,z⟩ := u
  have c : finrank K (Cohomology U 0) = 1 :=
    (trivialCohomologyBaseLinearEquiv K X 0).finrank_eq.symm.trans
      (finrank_cohomology_zero_trivial_eq_one_of_geometricallyIntegral K)
  have g : finrank K (Cohomology U 1) = 2 :=
    (trivialCohomologyBaseLinearEquiv K X 1).finrank_eq.symm.trans z
  obtain ⟨_,m,_,_⟩ := SectionCurve.actual_degree_nine_threeP_quotient_line_eval K M e z I D t
  let _ : Module.Finite K (Cohomology U 0) := Module.finite_of_finrank_pos (by rw [c]; decide)
  let _ : Module.Finite K (Cohomology M.obj 0) :=
    Scheme.Modules.finite_cohomology_of_isProper K _ _
  have a := count_observed_row I U R f
  rw [g,c,m] at a
  exact Nat.add_right_cancel (show finrank K Γ(R.E,⊤) + 2 = 7 + 2 from a)
end

section
/-! The pole costs exactly two global sections when the projected kernel covers the fibre -/
open EPI.Incidence.Coble.CurveEuler
variable [IsIntegral X] [IsProper (X ↘ Spec (.of K))]
  [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]

theorem five_after_twist (h : o ≫ (X ↘ Spec (.of K)) = 𝟙 _)
    (l : movingZeroRanks K I o.ker R.p) :
    let _ : Module K Γ(R.E,⊤) := globalSectionsBaseModule K X R.E
    finrank K Γ(R.E,⊤) = 7 → finrank K Γ(R.E ⊗ o.ker.sheaf,⊤) = 5 := by
  intro _ a
  let _ : Module.Finite K Γ(R.E,⊤) := Module.finite_of_finrank_pos (by rw [a]; decide)
  have c : Scheme.Modules.isFiniteLocallyFree X R.E :=
    (Scheme.Modules.isFiniteLocallyFree X).prop_X₂_of_shortExact R.short
      (Scheme.Modules.isFiniteLocallyFree X).prop_unit ((InvertibleSheaf.toFiniteLocallyFree X).obj M).property
  let J := o.ker^1
  let _ : J.subscheme.Over (Spec (.of K)) := ⟨J.subschemeι ≫ (X ↘ Spec (.of K))⟩
  let _ : J.subschemeι.IsOver (Spec (.of K)) := ⟨rfl⟩
  have k := (actual_native_spatial_point_power_row_section_rank K M R o h 1 (by decide)).2
  have u : movingZeroRanks K I J R.p := by simpa only [J,pow_one] using l
  have f : Function.Surjective (J.subschemeι.pullbackSectionsLE R.E ⊤ ⊤ J.subschemeι.preimage_top.ge) :=
    fun s => by
      obtain ⟨x,r⟩ := u.2.2.1 s
      exact ⟨x.val,r⟩
  have z := count_twist (K:=K) J c f
  have y := Nat.add_right_cancel (show finrank K Γ(R.E ⊗ J.sheaf,⊤) + 2 = 5 + 2 by
    exact (congrArg (_ + ·) k.symm).trans (z.trans a))
  exact (congrArg (fun D : X.IdealSheafData => finrank K Γ(R.E ⊗ D.sheaf,⊤))
    (show J = o.ker from pow_one _)).symm.trans y
end

section
/-! The double point test forces both dimensions and excludes the split extension -/
theorem no_section (p : V ⟶ W) (d : finrank K Γ(V,⊤) = 7) (h : finrank K Γ(W,⊤) = 8) :
    ¬ ∃ r : W ⟶ V, r ≫ p = 𝟙 W := by
  rintro ⟨r,j⟩
  let _ : Module.Finite K Γ(V,⊤) := Module.finite_of_finrank_pos (by rw [d]; decide)
  have i : Function.LeftInverse (linear K p) (linear K r) := fun x =>
    congrArg (fun f : W ⟶ W => f.app ⊤ x) j
  have n := LinearMap.finrank_le_finrank_of_injective i.injective
  rw [d,h] at n
  exact (by decide : ¬ (8:ℕ) ≤ 7) n


open EPI.Incidence.Coble.CurveEuler
variable [IsIntegral X] [IsProper (X ↘ Spec (.of K))]
  [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]
theorem counts_and_nonsplit [GeometricallyConnected (X ↘ Spec (.of K))]
    (h : o ≫ (X ↘ Spec (.of K)) = 𝟙 _)
    (e : M.eulerDegree K = 9) (u : HasGenus (X ↘ Spec (.of K)) 2)
    (D : I.IsEffectiveCartier) (t : D.toInvertibleSheaf.eulerDegree K = -3)
    (v : doubleTest I o R.p) :
    let _ : Module K Γ(R.E,⊤) := globalSectionsBaseModule K X R.E
    finrank K Γ(R.E,⊤) = 7 ∧ finrank K Γ(R.E ⊗ o.ker.sheaf,⊤) = 5 ∧
    ¬ ∃ r : M.obj ⟶ R.E, r ≫ R.p = 𝟙 M.obj := by
  intro _
  let _ : Smooth (X ↘ Spec (.of K)) := SmoothOfRelativeDimension.smooth 1 _
  have uu := u
  obtain ⟨_,z⟩ := uu
  obtain ⟨_,m,_,_⟩ := SectionCurve.actual_degree_nine_threeP_quotient_line_eval K M e z I D t
  obtain ⟨a,f⟩ := sharp_of_double (M:=M) R _ o h v e z D t
  have k := seven_of_observation (M:=M) R I f e u D t
  have b := ranks_on_twist (M:=M) R I o h a v
  exact ⟨k,five_after_twist (M:=M) R I o h b k,no_section R.p k m⟩
end

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
