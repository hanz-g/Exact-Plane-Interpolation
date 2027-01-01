import ConfigurationRing

/-! # A lower bound on the dimension of first-order deformations

The pulled-back Euler sequence bounds the space of ambient vector fields by eight.
The exceptional normal sequence identifies the logarithmic and ordinary H¹.
The velocity sequence then gives a lower bound without any versality hypothesis.
-/

namespace EPI.Incidence.SurfaceTrace
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualNormalConnecting EPI.Incidence.Coble.GeometricNef.Points
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow
open TauCeti.AlgebraicGeometry.LineBundleClass (mk mk_eq_mk_iff mk_surjective)
open scoped AlgebraicGeometry Classical
universe u
variable {X : Scheme.{u}}
open EPI.Incidence.Coble.SectionCurve EPI.Incidence.Coble.GeometricNef
open EPI.ActualSiteTensorSection EPI.ActualOpenDualFrame
open BiranII.NativeClosedLineDiagram BiranII.NativeIdealLineMultiplication
open BiranII.NativeClosedIdealLineExact
open MonoidalCategory CategoryTheory.Limits
open MonoidalClosed EPI.Incidence.NormalDirections.Tangent
open TauCeti.SymmetricAlgebra AlgebraicGeometry.Proj
open EPI.Incidence.NormalDirections.Nested
open TauCeti.AlgebraicGeometry.BlowupTower
open EPI.Incidence.NormalDirections EPI.Incidence.PlaneMotion
variable {Y : Scheme.{u}}
open EPI.ExtRow
open EPI.ExtRow.Thickening EPI.Incidence.Coble.NormalPencil
open IsLocalRing EPI.ActualNormalConnecting.Realized
open LineExtension
attribute [-instance] TrivSqZeroExt.algebra' TrivSqZeroExt.module
open Module
open scoped Matrix
open Scheme.IdealSheafData Opposite
open EPI.NativeProductBlowupTower
open RingTheory.Sequence

section
variable (K : Type u) [Field K] [X.Over (Spec (.of K))]
  {S : ShortComplex X.Modules} (h : S.ShortExact)

include h in
theorem zero_row_rank [Module.Finite K (Cohomology S.X₂ 0)]
    (v : Subsingleton (Cohomology S.X₁ 1)) :
    Module.Finite K (Cohomology S.X₃ 0) ∧
      finrank K (Cohomology S.X₃ 0) + finrank K (Cohomology S.X₁ 0) =
        finrank K (Cohomology S.X₂ 0) := by
  let f := cohomologyMapBaseLinear K X S.f 0
  let g := cohomologyMapBaseLinear K X S.g 0
  have : Mono S.f := h.mono_f
  have hin : Function.Injective f := cohomologyMap_injective S.f
  have hout : Function.Surjective g := cohomologyMap_surjective h 0 1 rfl v
  have he : Function.Exact f g := exact_cohomologyMap_cohomologyMap h 0
  refine ⟨Module.Finite.of_surjective g hout,?_⟩
  have d := g.finrank_range_add_finrank_ker
  rw [he.linearMap_ker_eq,LinearMap.finrank_range_of_inj hin,
    LinearMap.range_eq_top.mpr hout,finrank_top] at d
  exact d

include h in
/-- The rank lower bound from H⁰ of the velocity target and the
maximum number of global projective fields. -/
theorem one_row_lower [Module.Finite K (Cohomology S.X₂ 0)]
    [Module.Finite K (Cohomology S.X₃ 0)] (v : Subsingleton (Cohomology S.X₂ 1)) :
    Module.Finite K (Cohomology S.X₁ 1) ∧
      finrank K (Cohomology S.X₃ 0) ≤
        finrank K (Cohomology S.X₂ 0) + finrank K (Cohomology S.X₁ 1) := by
  let f := cohomologyMapBaseLinear K X S.g 0
  let g := cohomologyδBaseLinear K X h 0 1 rfl
  have hout : Function.Surjective g := cohomologyδ_surjective h 0 1 rfl v
  have he : Function.Exact f g := exact_cohomologyMapBaseLinear_cohomologyδBaseLinear K X h 0
  refine ⟨Module.Finite.of_surjective g hout,?_⟩
  have d := g.finrank_range_add_finrank_ker
  rw [he.linearMap_ker_eq,LinearMap.range_eq_top.mpr hout,finrank_top] at d
  have e := f.finrank_range_le
  omega
end

section
variable {K : Type u} [Field K] {V : Type u} [AddCommGroup V] [Module K V] {n : ℕ}
variable (T : BlowupTower (Proj (homogeneousSubmodule K V)) n X)
  (hT : IsRegularPointTower _ T)
  [X.Over (Spec (.of K))] [T.toBase.IsOver (Spec (.of K))]

include hT in
theorem twist_sections (hV : Module.finrank K V = 3) :
    finrank K (Cohomology (functional
      ((Scheme.Modules.pullback T.toBase).obj (twistingSheaf (homogeneousSubmodule K V) (-1)))) 0) =
      3 := by
  have := Module.finite_of_finrank_eq_succ hV
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R:=K) (by omega)
  obtain ⟨i⟩ := pull_twist_dual T.toBase (-1)
  let L : InvertibleSheaf (Proj (homogeneousSubmodule K V)) :=
    ⟨twistingSheaf (homogeneousSubmodule K V) (-(-1)),inferInstance⟩
  let F : FiniteLocallyFreeSheaf (Proj (homogeneousSubmodule K V)) := ⟨L.obj,inferInstance,inferInstance⟩
  obtain ⟨e⟩ := IsRegularPointTower.nonempty_cohomologyLinearEquiv_pullback K hT F 0
  refine (cohomologyBaseLinearEquivOfIso K i 0).finrank_eq.trans (e.finrank_eq.symm.trans ?_)
  change finrank K (Cohomology (twistingSheaf (homogeneousSubmodule K V) (-(-1))) 0) = 3
  simpa using finrank_cohomology_zero_twistingSheaf 1 (Module.finBasisOfFinrankEq K V hV)
end

section
universe v
variable {k : Type u} [Field k] {M : Type v} [AddCommGroup M] [Module k M]
   {V : Fin 3 → Type v} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]

theorem three_coordinates (a : ∀ i, M →ₗ[k] V i) (b : ∀ i, V i →ₗ[k] M)
    (h : (∑ i, (b i).comp (a i)) = LinearMap.id)
    (r : ∀ i, finrank k (V i) = 3) :
    Module.Finite k M ∧ finrank k M ≤ 9 := by
  have : ∀ i, Module.Finite k (V i) := fun i => Module.finite_of_finrank_eq_succ (r i)
  let L : M →ₗ[k] (∀ i, V i) := LinearMap.pi a
  have hi : Function.Injective L := by
    intro x y e
    rw [← LinearMap.id_apply (R:=k) x,← LinearMap.id_apply (R:=k) y,← h,
      LinearMap.sum_apply,LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun i _ => congrArg (b i) (congrFun e i)
  refine ⟨Module.Finite.of_injective L hi,
    (LinearMap.finrank_le_finrank_of_injective hi).trans ?_⟩
  rw [Module.finrank_pi_fintype]
  simp [r]
end

section
variable (K : Type u) [Field K] [Y.Over (Spec (.of K))] (π : Y ⟶ X)

/-- The three Euler summands together contribute at most nine sections. -/
theorem three_summands (F : Fin 3 → X.Modules) [HasBiproduct F]
    (r : ∀ i, finrank K (Cohomology (functional ((Scheme.Modules.pullback π).obj (F i))) 0) = 3) :
    let H := Cohomology (functional ((Scheme.Modules.pullback π).obj (⨁ F))) 0
    Module.Finite K H ∧ finrank K H ≤ 9 := by
  intro H
  let d := 0
  let G := Scheme.Modules.pullback π
  let M := functional (G.obj (⨁ F))
  let a (i : Fin 3) := transposeMap (G.map (biproduct.ι F i))
  let b (i : Fin 3) := transposeMap (G.map (biproduct.π F i))
  have h : (∑ i, (cohomologyMapBaseLinear K Y (b i) d).comp
      (cohomologyMapBaseLinear K Y (a i) d)) = LinearMap.id := by
    calc
      _ = ∑ i, cohomologyMapBaseLinear K Y (a i ≫ b i) d :=
        Finset.sum_congr rfl fun i _ => (cohomologyMapBaseLinear_comp K Y (a i) (b i) d).symm
      _ = cohomologyMapBaseLinear K Y (∑ i, a i ≫ b i) d :=
        (cohomologyMapBaseLinear_sum K Y Finset.univ (fun i => a i ≫ b i) d).symm
      _ = cohomologyMapBaseLinear K Y (𝟙 M) d :=
        congrArg (fun f => cohomologyMapBaseLinear K Y f d) (pulled_dual_total π F)
      _ = _ := cohomologyMapBaseLinear_id K Y M d
  exact three_coordinates (fun i => cohomologyMapBaseLinear K Y (a i) d)
    (fun i => cohomologyMapBaseLinear K Y (b i) d) h r
end

section
variable (K : Type u) [Field K] [X.Over (Spec (.of K))]
   [GeometricallyIntegral (X ↘ Spec (.of K))] [X.IsProjectiveOver K]
   {A B : X.Modules}

/-- The Euler quotient removes the scalar field. -/
theorem dual_quotient_sections (P : ExtRow A B) [P.E.IsFinitePresentation]
    [A.IsFinitePresentation] (e : B ≅ 𝟙_ X.Modules) (z : Acyclic X)
    (middle : Module.Finite K (Cohomology (functional P.E) 0) ∧
      finrank K (Cohomology (functional P.E) 0) ≤ 9) :
    Module.Finite K (Cohomology (functional A) 0) ∧
      finrank K (Cohomology (functional A) 0) ≤ 8 := by
  have : ∀ x : X, Module.Projective (X.presheaf.stalk x) (B.presheaf.stalk x) :=
    unit_projective e
  obtain ⟨t⟩ := dual_of_unit_line e
  have one : finrank K (Cohomology (functional B) 0) = 1 :=
    (cohomologyBaseLinearEquivOfIso K (t ≪≫ (trivialToUnit X).symm) 0).finrank_eq.trans
      (finrank_cohomology_zero_trivial_eq_one_of_geometricallyIntegral K)
  have hz := (Scheme.Modules.subsingleton_cohomology_congr t 1).mpr (z 0)
  have := middle.1
  obtain ⟨finite,r⟩ := zero_row_rank K (dual_row P) hz
  change finrank K (Cohomology (functional A) 0) + finrank K (Cohomology (functional B) 0) =
    finrank K (Cohomology (functional P.E) 0) at r
  rw [one] at r
  exact ⟨finite,Nat.le_of_succ_le_succ (r.le.trans middle.2)⟩
end

section
variable {A : X.Modules}
theorem pulled_sections (K : Type u) [Field K] [Y.Over (Spec (.of K))]
    (π : Y ⟶ X) [GeometricallyIntegral (Y ↘ Spec (.of K))] [Y.IsProjectiveOver K] (z : Acyclic Y)
    (F : Fin 3 → X.Modules) [HasBiproduct F] (f : A ⟶ ⨁ F)
    (g : ⨁ F ⟶ 𝟙_ X.Modules)
    (s : ∃ t : f ≫ g = 0, (ShortComplex.mk f g t).ShortExact)
    [((Scheme.Modules.pullback π).obj A).IsFinitePresentation]
    [((Scheme.Modules.pullback π).obj (⨁ F)).IsFinitePresentation]
    (r : ∀ i, finrank K (Cohomology (functional ((Scheme.Modules.pullback π).obj (F i))) 0) = 3) :
    Module.Finite K (Cohomology (functional ((Scheme.Modules.pullback π).obj A)) 0) ∧
      finrank K (Cohomology (functional ((Scheme.Modules.pullback π).obj A)) 0) ≤ 8 := by
  obtain ⟨t,ht⟩ := s
  let P : ExtRow A (unitLine X) := ⟨⨁ F,f,g,t,ht⟩
  let G := Scheme.Modules.pullback π
  let S := P.sc.map G
  let Q : ExtRow (G.obj A) (G.obj (unitLine X)) :=
    ⟨G.obj (⨁ F), G.map f, G.map g, S.zero, pull_exact P π⟩
  have : Q.E.IsFinitePresentation := inferInstanceAs ((G.obj (⨁ F)).IsFinitePresentation)
  exact dual_quotient_sections K Q (pullbackObjUnitIso π) z (three_summands K π F r)
end

section
variable {K : Type u} [Field K] {V : Type u} [AddCommGroup V] [Module K V] {n : ℕ}
variable (T : BlowupTower (Proj (homogeneousSubmodule K V)) n X)
  (hT : IsRegularPointTower _ T)
  [X.Over (Spec (.of K))] [T.toBase.IsOver (Spec (.of K))]

variable [IsAlgClosed K]
include hT in
theorem ambient_sections (hV : Module.finrank K V = 3) :
    Module.Finite K (Cohomology (functional (baseForms K T.toBase)) 0) ∧
      finrank K (Cohomology (functional (baseForms K T.toBase)) 0) ≤ 8 := by
  obtain ⟨i,j,s,_⟩ := marked_plane K hV T hT
  have := SmoothOfRelativeDimension.smooth 2 (X ↘ Spec (.of K))
  have := smooth_integral (X ↘ Spec (.of K))
  have := Module.finite_of_finrank_eq_succ hV
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R:=K) (by omega)
  have : SmoothOfRelativeDimension 2 ((Proj (homogeneousSubmodule K V)) ↘ Spec (.of K)) := by
    change SmoothOfRelativeDimension 2 (projToSpec K V)
    simpa using smoothOfRelativeDimension_projToSpec K (Module.finBasisOfFinrankEq K V hV)
  let b : Module.Basis (Fin (2+1)) K V := Module.finBasisOfFinrankEq K V hV
  let F : Fin (2+1) → ((Proj (homogeneousSubmodule K V))).Modules := fun _ => twistingSheaf (homogeneousSubmodule K V) (-1)
  have : ∀ j, (F j).IsFinitePresentation :=
    fun j => inferInstanceAs (twistingSheaf (homogeneousSubmodule K V) (-1)).IsFinitePresentation
  exact pulled_sections K T.toBase (tower_acyclic K hV T hT) F (eulerI b)
    (eulerP b) (euler_exact b) (fun _ => twist_sections T hT hV)
end

section
variable {K : Type u} [Field K] [X.Over (Spec (.of K))] [X.IsProjectiveOver K]
  {n : ℕ} (E : Fin n → X.IdealSheafData)
  [∀ i, GeometricallyIntegral ((E i).subscheme ↘ Spec (.of K))]
  [HasBiproduct (slots E)]

/-- Each exceptional curve contributes its two global constant velocities. -/
theorem velocity_rank :
    Module.Finite K (Cohomology (⨁ (slots E)) 0) ∧
    finrank K (Cohomology (⨁ (slots E)) 0) = n * 2 := by
  have one (i : Fin n × Fin 2) : finrank K (Cohomology (slots E i) 0) = 1 :=
    (readMotionLine K E i 0).finrank_eq.trans
      (finrank_cohomology_zero_trivial_eq_one_of_geometricallyIntegral K)
  have : ∀ i, Module.Finite K (Cohomology (slots E i) 0) :=
    fun i => Module.finite_of_finrank_eq_succ (one i)
  let e := cohomologyBiproductLinearEquiv K (slots E) 0
  refine ⟨Module.Finite.of_injective e.toLinearMap e.injective,e.finrank_eq.trans ?_⟩
  rw [Module.finrank_pi_fintype]
  simp [one]
end

section
variable {K : Type u} [Field K] [X.Over (Spec (.of K))]
variable [IsAlgClosed K] {V : Type u} [AddCommGroup V] [Module K V] {n : ℕ}
  (hV : Module.finrank K V = 3)
  (T : BlowupTower (Proj (homogeneousSubmodule K V)) n X)
  (hT : IsRegularPointTower _ T) [T.toBase.IsOver (Spec (.of K))]
  (E : Fin n → X.IdealSheafData) [HasBiproduct (branches E)] [HasBiproduct (slots E)]
  [∀ i, IsIntegral (E i).subscheme]
  [∀ i, SmoothOfRelativeDimension 1 ((E i).subscheme ↘ Spec (.of K))]
  (h : ∀ i, (E i).IsEffectiveCartier)
  (cl : ∀ i, Coble.SectionCurve.divisor (h i) =
    totalClass (line K V) T 0 (-Pi.single i 1))
  (a : axesOn E (baseForms K T.toBase)) (B : BlowupAtlas K T.toBase E a)

include hV hT cl B

/-- The tangent cohomology has dimension at least the number of
independent displacements. This direction uses no slice or frame. -/
theorem tangent_lower_bound :
    (n - 4) * 2 ≤ finrank K (Cohomology (tangent K X) 1) := by
  have ambient := ambient_sections T hT hV
  obtain ⟨i,j,s,P,m⟩ := marked_plane K hV T hT
  have := SmoothOfRelativeDimension.smooth 2 (X ↘ Spec (.of K))
  have := TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_of_smooth (X ↘ Spec (.of K))
  have := smooth_integral (X ↘ Spec (.of K))
  have : ∀ i, GeometricallyIntegral ((E i).subscheme ↘ Spec (.of K)) := by
    intro k
    have := SmoothOfRelativeDimension.smooth 1 ((E k).subscheme ↘ Spec (.of K))
    exact smooth_integral _
  have := Module.finite_of_finrank_eq_succ hV
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R:=K) (by omega)
  have : SmoothOfRelativeDimension 2 ((Proj (homogeneousSubmodule K V)) ↘ Spec (.of K)) := by
    change SmoothOfRelativeDimension 2 (projToSpec K V)
    simpa using smoothOfRelativeDimension_projToSpec K (Module.finBasisOfFinrankEq K V hV)
  have dim := topologicalKrullDim_eq_of_smoothOfRelativeDimension (X ↘ Spec (.of K)) (n:=2)
  have ac := tower_acyclic K hV T hT
  have c : ∀ k, Coble.SectionCurve.divisor (h k) = signedClass P 0
      (-@Pi.single (Fin n) (fun _ => ℤ) _ (fun _ _ => Classical.propDecidable _) k 1) := by
    rw [Subsingleton.elim (α := DecidableEq (Fin n))
      (fun _ _ => Classical.propDecidable _) (inferInstance : DecidableEq (Fin n))]
    exact fun k => (cl k).trans (m _ _).symm
  have F := plane_fields T hT hV
  have hseq := exceptional_log_sequence K T.toBase E a B h
  have zero : ∀ l, Subsingleton (Cohomology (normal (E l)) 0) := by
    intro l
    apply negative_normal (K:=K) (h l)
    rw [c]
    have w := (exceptional_numbers P dim.le l).1
    exact lt_of_eq_of_lt w (by decide)
  have trivial : Subsingleton (Cohomology (⨁ (branches E)) 0) :=
    (normalCohomology K E 0).injective.subsingleton
  have bij := cohomologyMap_f_bijective hseq 0 1 rfl trivial
    (exceptional_normals P dim.le ac E h c 0)
  let w := LinearEquiv.ofBijective
    (cohomologyMapBaseLinear K X (logSequence K E).f 1) bij
  obtain ⟨z,t⟩ := velocity_sequence K T.toBase E a B h
  obtain ⟨ff,dimV⟩ := velocity_rank (K:=K) E
  have := ambient.1
  have bound := (one_row_lower K t (F 0)).2
  change finrank K (Cohomology (⨁ (slots E)) 0) ≤
    finrank K (Cohomology (functional (baseForms K T.toBase)) 0) +
    finrank K (Cohomology (logSequence K E).X₁ 1) at bound
  rw [dimV,w.finrank_eq] at bound
  have lt : n * 2 ≤ 8 + finrank K (Cohomology (tangent K X) 1) :=
    bound.trans (Nat.add_le_add_right ambient.2 _)
  omega
end

end
end EPI.Incidence.SurfaceTrace
