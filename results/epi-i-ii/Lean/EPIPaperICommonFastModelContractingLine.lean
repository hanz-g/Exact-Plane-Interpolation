import EPIPaperICommonFastModelChainDegrees
import EPIPaperICommonLineCoverMarkedCoordinate

/-! I, §7.1. The horizontal marked line bundle on the regular family cuts one reduced point of the root, and is trivial on both internal chains. -/

namespace EPI.Incidence.Coble.AlgebraicGerm.FastModel
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
open Scheme.IdealSheafData
open EPI.ActualNormalConnecting
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open TwoWeights.BinaryFrame
universe u
variable {K : Type u} [Field K]

section
/-! I, §7.1. The whole horizontal section misses every curve to be contracted, scheme-theoretically. -/
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.Copies EPI.Incidence.Coble.BlowCenter
open EPI.Incidence.Coble.BlowBase EPI.Incidence.Coble.LocalDisk
open EPI.Incidence.Coble.RelativeCurve EPI.Incidence.Coble.Bridge EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.ProjectiveMarks EPI.Incidence.Coble.FastCurve
open EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.FiberEquation
open ModifiedCentre (gentleStrict swiftStrict actual_swift_strict_cartier actual_swift_model_conormal)
open Thickness (diskMap baseMap)
open ActualSecondGeometry TwoWeights TwoWeights.Applications
open EPIOneMarkedRees Hartogs
attribute [local instance] overClosed Hartogs.over
attribute [local instance 2100] Field.toCommRing
variable [CharZero K] [IsAlgClosed K]
    {e : FieldOfDefinition →+* K} {v : Ten → Geometric K × Geometric K}
    {f s : Bin (Geometric K)} {T : FastContacts.Family e v f}
    {μ : Geometric K} {V : Cover T (μ • s)}
    {W : Ten → Fin 2 → PowerSeries K} {t : BlowBase.central e ⟶ Surface W}
    {a : FiberEquation.Complete V W}
    {h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t}
    {A : MarkedRows v f s}
open SpecialUnion (swiftPiece)
open ModifiedCentre (Old)
open CenterMeet
variable {P : Fin 2 → Geometric K} {y : Input → PowerSeries K}
open SpecialUnion (special swiftBridge)
open EPI.FastChain.LineCover (origin)
open IsLocalRing
variable {σ : SpecOf (PowerSeries K) ⟶ (swiftStrict V t).subscheme}
open FastContacts RulingPoint TauCeti.AlgebraicGeometry.Chow
open EPI.Mixed EPI.Elliptic
open EPI.FastChain (bigLoop smallLoop stretch along across dot)
variable {ψ : Fin 11 → ((FiberEquation.center V).subscheme ⟶ AlphaActualSecond V t)}
    {θ : (FiberEquation.center V).subscheme ⟶ AlphaActualSecond V t}
open SpecialUnion (parametrization)
open EPI.FastChain.LineCover (origin_closed principal_mark)
variable (x : MarkedFamily A a h) (g : Diagram a h ψ θ)

theorem MarkedFamily.closed (x : MarkedFamily A a h) : IsClosedImmersion x.section₀ := by
  have := x.smoothing.family.proper
  exact x.section₀.isClosedImmersion_of_comp_eq_id x.base

theorem MarkedFamily.markedCartier (x : MarkedFamily A a h) :
    x.section₀.ker.IsEffectiveCartier := by
  have := x.smoothing.family.proper
  have := x.smooth
  exact (principal_mark x.base x.inside x.inside).1

include x g in
theorem internal_avoids_mark (B : Vertex) (hB : B ≠ lineV) :
    (actualSwiftVertexIdeal a h ψ B).comap (x.section₀ ≫ (swiftStrict V t).subschemeι) = ⊤ := by
  apply (comap_eq_top_iff _ _).mpr
  apply Scheme.preimage_eq_top_of_closedPoint_mem
  rw [← origin_closed]
  change (origin K ≫ x.section₀ ≫ (swiftStrict V t).subschemeι) (closedPoint K) ∉
    (actualSwiftVertexIdeal a h ψ B).support
  cases B with
  | inl i =>
    rw [← x.through]
    have : IsClosedImmersion (swiftPiece a h (OldNodes.position i)) :=
      (SpecialUnion.embeddings a h).1 _
    change _ ∉ ((swiftPiece a h (OldNodes.position i)).ker.support : Set (AlphaActualSecond V t))
    rw [TwoBranches.support_range]
    exact fun w => Set.disjoint_left.mp (TwoBranches.separate_old a h _ _ (OldNodes.position.injective.ne
      (show i ≠ none from fun r => hB (by rw [r];rfl)))) w (Set.mem_range_self _)
  | inr i =>
    have := alpha_actual_second_center_closed (V:=V) h
    have j : swiftBridge V t = ⨅ j, (ψ j).ker := g.swift.kernel rfl
    intro w
    apply ((comap_eq_top_iff _ _).mp x.off).ge (Set.mem_univ (origin K (closedPoint K)))
    exact support_antitone (show alphaActualSecondExceptionalIdeal V t ≤ (ψ i).ker from
      le_sup_right.trans (j.le.trans (iInf_le _ i))) w
end

section
/-! I, §7.1. The horizontal pole line is trivial on every internal curve. -/
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.Copies EPI.Incidence.Coble.BlowCenter
open EPI.Incidence.Coble.BlowBase EPI.Incidence.Coble.LocalDisk
open EPI.Incidence.Coble.RelativeCurve EPI.Incidence.Coble.Bridge EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.ProjectiveMarks EPI.Incidence.Coble.FastCurve
open EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.FiberEquation
open ModifiedCentre (gentleStrict swiftStrict actual_swift_strict_cartier actual_swift_model_conormal)
open Thickness (diskMap baseMap)
open ActualSecondGeometry TwoWeights TwoWeights.Applications
open EPIOneMarkedRees Hartogs
attribute [local instance] overClosed Hartogs.over
attribute [local instance 2100] Field.toCommRing
variable [CharZero K] [IsAlgClosed K]
    {e : FieldOfDefinition →+* K} {v : Ten → Geometric K × Geometric K}
    {f s : Bin (Geometric K)} {T : FastContacts.Family e v f}
    {μ : Geometric K} {V : Cover T (μ • s)}
    {W : Ten → Fin 2 → PowerSeries K} {t : BlowBase.central e ⟶ Surface W}
    {a : FiberEquation.Complete V W}
    {h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t}
    {A : MarkedRows v f s}
open SpecialUnion (swiftPiece)
open ModifiedCentre (Old)
open CenterMeet
variable {P : Fin 2 → Geometric K} {y : Input → PowerSeries K}
open SpecialUnion (special swiftBridge)
open EPI.FastChain.LineCover (origin)
open IsLocalRing
variable {σ : SpecOf (PowerSeries K) ⟶ (swiftStrict V t).subscheme}
open FastContacts RulingPoint TauCeti.AlgebraicGeometry.Chow
open EPI.Mixed EPI.Elliptic
open EPI.FastChain (bigLoop smallLoop stretch along across dot)
variable {ψ : Fin 11 → ((FiberEquation.center V).subscheme ⟶ AlphaActualSecond V t)}
    {θ : (FiberEquation.center V).subscheme ⟶ AlphaActualSecond V t}
open SpecialUnion (parametrization)
open EPI.FastChain.LineCover (origin_closed principal_mark)
variable (x : MarkedFamily A a h) (g : Diagram a h ψ θ)

theorem missed_line {X Y Z S : Scheme.{u}} {j : X ⟶ S} {σ : Z ⟶ X}
    [IsClosedImmersion σ] (d : σ.ker.IsEffectiveCartier)
    (i : Y ⟶ X) [IsClosedImmersion (i ≫ j)] {J : S.IdealSheafData}
    (e : (i ≫ j).ker = J) (h : J.comap (σ ≫ j) = ⊤) :
    σ.ker.comap i = ⊤ ∧ LineBundleClass.mk (lineOn i (withPole d)) = 1 := by
  have w : σ.ker.comap i = ⊤ := by
    apply (comap_eq_top_iff _ _).mpr
    apply top_unique
    intro y _
    change i y ∉ (σ.ker.support : Set X)
    rw [TwoBranches.support_range]
    rintro ⟨p,hp⟩
    apply ((comap_eq_top_iff _ _).mp h).ge (Set.mem_univ p)
    change j (σ p) ∈ (J.support : Set S)
    rw [hp,← e,Scheme.Hom.support_ker]
    exact subset_closure (Set.mem_range_self _)
  refine ⟨w,?_⟩
  have v : (σ.ker.comap i).IsEffectiveCartier := w ▸ isEffectiveCartier_top Y
  unfold lineOn
  rw [← LineBundleClass.pullback_mk]
  change LineBundleClass.pullback i (LineBundleClass.mk d.toInvertibleSheaf)⁻¹ = 1
  have k {M : Y.IdealSheafData} (q : M.IsEffectiveCartier) (t : M = ⊤) :
      LineBundleClass.mk q.toInvertibleSheaf = 1 := by
    subst M
    exact mk_toInvertibleSheaf_top
  rw [LineBundleClass.pullback_inv,d.pullback_mk_toInvertibleSheaf v,k v w,inv_one]

include x g in
theorem internal_trivial (B : Vertex) (hB : B ≠ lineV)
    (i : (actualSwiftVertexIdeal a h ψ B).subscheme ⟶ (swiftStrict V t).subscheme)
    (e : i ≫ (swiftStrict V t).subschemeι = (actualSwiftVertexIdeal a h ψ B).subschemeι) :
    x.section₀.ker.comap i = ⊤ ∧
      LineBundleClass.mk (lineOn i (withPole x.markedCartier)) = 1 := by
  have := x.closed
  have : IsClosedImmersion (i ≫ (swiftStrict V t).subschemeι) := by rw [e];infer_instance
  exact missed_line x.markedCartier i (by rw [e,ker_subschemeι]) (internal_avoids_mark x g B hB)
end

section
/-! I, §7.1. The section cuts out the given point of the line with its reduced scheme structure. -/
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.Copies EPI.Incidence.Coble.BlowCenter
open EPI.Incidence.Coble.BlowBase EPI.Incidence.Coble.LocalDisk
open EPI.Incidence.Coble.RelativeCurve EPI.Incidence.Coble.Bridge EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.ProjectiveMarks EPI.Incidence.Coble.FastCurve
open EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.FiberEquation
open ModifiedCentre (gentleStrict swiftStrict actual_swift_strict_cartier actual_swift_model_conormal)
open Thickness (diskMap baseMap)
open ActualSecondGeometry TwoWeights TwoWeights.Applications
open EPIOneMarkedRees Hartogs
attribute [local instance] overClosed Hartogs.over
attribute [local instance 2100] Field.toCommRing
variable [CharZero K] [IsAlgClosed K]
    {e : FieldOfDefinition →+* K} {v : Ten → Geometric K × Geometric K}
    {f s : Bin (Geometric K)} {T : FastContacts.Family e v f}
    {μ : Geometric K} {V : Cover T (μ • s)}
    {W : Ten → Fin 2 → PowerSeries K} {t : BlowBase.central e ⟶ Surface W}
    {a : FiberEquation.Complete V W}
    {h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t}
    {A : MarkedRows v f s}
open SpecialUnion (swiftPiece)
open ModifiedCentre (Old)
open CenterMeet
variable {P : Fin 2 → Geometric K} {y : Input → PowerSeries K}
open SpecialUnion (special swiftBridge)
open EPI.FastChain.LineCover (origin)
open IsLocalRing
variable {σ : SpecOf (PowerSeries K) ⟶ (swiftStrict V t).subscheme}
open FastContacts RulingPoint TauCeti.AlgebraicGeometry.Chow
open EPI.Mixed EPI.Elliptic
open EPI.FastChain (bigLoop smallLoop stretch along across dot)
variable {ψ : Fin 11 → ((FiberEquation.center V).subscheme ⟶ AlphaActualSecond V t)}
    {θ : (FiberEquation.center V).subscheme ⟶ AlphaActualSecond V t}
open SpecialUnion (parametrization)
open EPI.FastChain.LineCover (origin_closed principal_mark)
variable (x : MarkedFamily A a h) (g : Diagram a h ψ θ)
attribute [local instance] CurveEuler.groundOver
open ProjCoordinates (space ground)

theorem through_subcurve {X Y S F : Scheme.{u}} {π : X ⟶ S} {σ : S ⟶ X} {p : Y ⟶ F}
    {i : Y ⟶ X} [Mono i] {b : F ⟶ S} [Mono b] {w : F ⟶ Y}
    (s : σ ≫ π = 𝟙 _) (k : i ≫ π = p ≫ b) (e : w ≫ i = b ≫ σ) :
    w ≫ p = 𝟙 F ∧ IsPullback w b i σ := by
  constructor
  · rw [← cancel_mono b,Category.assoc,← k,← Category.assoc,e,Category.assoc,s,
      Category.comp_id,Category.id_comp]
  refine IsPullback.mk' e (fun _ _ _ _ q => (cancel_mono b).mp q) ?_
  intro Z a c h
  have v : (a ≫ p) ≫ b = c := by rw [Category.assoc,← k,← Category.assoc,h,Category.assoc,s,
    Category.comp_id]
  exact ⟨a ≫ p,(cancel_mono i).mp (by rw [Category.assoc,e,← Category.assoc,v,h]),v⟩

include x g in
theorem root_curve :
    ∃ i : space K 1 ⟶ (swiftStrict V t).subscheme, IsClosedImmersion i ∧
      i ≫ (swiftStrict V t).subschemeι = swiftPiece a h (OldNodes.position none) ∧
      i ≫ baseMap (swiftStrict V t) (diskMap V t) = ground K 1 ≫ origin K ∧
      x.specialPoint ≫ ground K 1 = 𝟙 _ ∧ x.section₀.ker.comap i = x.specialPoint.ker := by
  let J := swiftStrict V t ⊔ SpecialUnion.special V t
  let l := swiftPiece a h (OldNodes.position none)
  have : IsClosedImmersion l := (SpecialUnion.embeddings a h).1 _
  have k : J.subschemeι.ker ≤ l.ker := by
    rw [ker_subschemeι]
    exact g.fast_union.le.trans (inf_le_left.trans (iInf_le _ _))
  let z := IsClosedImmersion.lift J.subschemeι l k
  have w : z ≫ J.subschemeι = l := IsClosedImmersion.lift_fac _ _ _
  let j := actualSwiftScalarCentralToTotal V t
  let i := z ≫ j
  have p : i ≫ (swiftStrict V t).subschemeι = l := by
    rw [show i = z ≫ j from rfl,Category.assoc,show j ≫ (swiftStrict V t).subschemeι =
      J.subschemeι from inclusion_subschemeι _,w]
  have : IsClosedImmersion (i ≫ (swiftStrict V t).subschemeι) := by rw [p];infer_instance
  have : IsClosedImmersion i := IsClosedImmersion.of_comp i (swiftStrict V t).subschemeι
  have sq : IsPullback j (J.subscheme ↘ Spec (.of K))
      (baseMap (swiftStrict V t) (diskMap V t)) (origin K) :=
    CurveEuler.central_square (e:=rfl) x.smoothing.central _
  have eq : z ≫ J.subscheme ↘ Spec (.of K) = ground K 1 := by
    change z ≫ J.subschemeι ≫ diskMap V t ≫ CurveEuler.fieldMap K = _
    rw [← Category.assoc,w]
    exact main_ground a h
  have F : i ≫ baseMap (swiftStrict V t) (diskMap V t) = ground K 1 ≫ origin K := by
    rw [show i = z ≫ j from rfl,Category.assoc,sq.w,← Category.assoc,eq]
  have : IsClosedImmersion (origin K) :=
    IsClosedImmersion.spec_of_surjective _ PowerSeries.constantCoeff_surj
  have := x.closed
  have t₀ : x.specialPoint ≫ i = origin K ≫ x.section₀ := by
    rw [← cancel_mono (swiftStrict V t).subschemeι,Category.assoc,p,Category.assoc]
    exact x.through
  obtain ⟨b,d⟩ := through_subcurve x.base F t₀
  exact ⟨i,inferInstance,p,F,b,(ker_eq_comap_of_isPullback _ d).symm⟩
end

section
/-! I, §7.1. The nth pole line on the total family has degree n on a smooth component through the section. -/
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.Copies EPI.Incidence.Coble.BlowCenter
open EPI.Incidence.Coble.BlowBase EPI.Incidence.Coble.LocalDisk
open EPI.Incidence.Coble.RelativeCurve EPI.Incidence.Coble.Bridge EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.ProjectiveMarks EPI.Incidence.Coble.FastCurve
open EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.FiberEquation
open ModifiedCentre (gentleStrict swiftStrict actual_swift_strict_cartier actual_swift_model_conormal)
open Thickness (diskMap baseMap)
open ActualSecondGeometry TwoWeights TwoWeights.Applications
open EPIOneMarkedRees Hartogs
attribute [local instance] overClosed Hartogs.over
attribute [local instance 2100] Field.toCommRing
variable [CharZero K] [IsAlgClosed K]
    {e : FieldOfDefinition →+* K} {v : Ten → Geometric K × Geometric K}
    {f s : Bin (Geometric K)} {T : FastContacts.Family e v f}
    {μ : Geometric K} {V : Cover T (μ • s)}
    {W : Ten → Fin 2 → PowerSeries K} {t : BlowBase.central e ⟶ Surface W}
    {a : FiberEquation.Complete V W}
    {h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t}
    {A : MarkedRows v f s}
open SpecialUnion (swiftPiece)
open ModifiedCentre (Old)
open CenterMeet
variable {P : Fin 2 → Geometric K} {y : Input → PowerSeries K}
open SpecialUnion (special swiftBridge)
open EPI.FastChain.LineCover (origin)
open IsLocalRing
variable {σ : SpecOf (PowerSeries K) ⟶ (swiftStrict V t).subscheme}
open FastContacts RulingPoint TauCeti.AlgebraicGeometry.Chow
open EPI.Mixed EPI.Elliptic
open EPI.FastChain (bigLoop smallLoop stretch along across dot)
variable {ψ : Fin 11 → ((FiberEquation.center V).subscheme ⟶ AlphaActualSecond V t)}
    {θ : (FiberEquation.center V).subscheme ⟶ AlphaActualSecond V t}
open SpecialUnion (parametrization)
open EPI.FastChain.LineCover (origin_closed principal_mark)
variable (x : MarkedFamily A a h) (g : Diagram a h ψ θ)
attribute [local instance] CurveEuler.groundOver
open ProjCoordinates (space ground)
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology)

def poleLine {X : Scheme.{u}} {I : X.IdealSheafData} (b : I.IsEffectiveCartier)
    (n : ℕ) : InvertibleSheaf X := withPole (TauCeti.isEffectiveCartier_pow b n)

theorem pole_restriction {X Y : Scheme.{u}} {I : X.IdealSheafData} (b : I.IsEffectiveCartier)
    (n : ℕ) (i : Y ⟶ X) :
    LineBundleClass.mk (lineOn i (poleLine b n)) =
      LineBundleClass.mk (lineOn i (withPole b)) ^ n := by
  unfold lineOn
  rw [← LineBundleClass.pullback_mk,← LineBundleClass.pullback_mk]
  change LineBundleClass.pullback i
    (LineBundleClass.mk (TauCeti.isEffectiveCartier_pow b n).toInvertibleSheaf)⁻¹ =
    LineBundleClass.pullback i (LineBundleClass.mk b.toInvertibleSheaf)⁻¹ ^ n
  rw [mk_toInvertibleSheaf_pow b n,← inv_pow,LineBundleClass.pullback_pow]

omit [CharZero K] [IsAlgClosed K] in
theorem pole_degree {X C : Scheme.{u}} [IsIntegral C] [C.Over (SpecOf K)]
    [IsProper (C ↘ SpecOf K)] [SmoothOfRelativeDimension 1 (C ↘ SpecOf K)]
    {I : X.IdealSheafData} (b : I.IsEffectiveCartier) (n : ℕ) (i : C ⟶ X)
    (p : SpecOf K ⟶ C) (e : p ≫ C ↘ SpecOf K = 𝟙 _) (w : I.comap i = p.ker) :
    (lineOn i (poleLine b n)).eulerDegree K = n := by
  let : RelativeDimensionLE 1 (C ↘ SpecOf K) :=
    relativeDimensionLE_of_smoothOfRelativeDimension 1 _
  have t₀ := (relativeDimensionLE_iff_of_field (C ↘ SpecOf K)).mp
    (inferInstance : RelativeDimensionLE 1 (C ↘ SpecOf K))
  let : FiniteDimensional K (Cohomology (InvertibleSheaf.trivial C).obj 0) :=
    Scheme.Modules.finiteDimensional_cohomology_trivial_of_topologicalKrullDim_le_one K t₀ 0
  let : FiniteDimensional K (Cohomology (InvertibleSheaf.trivial C).obj 1) :=
    Scheme.Modules.finiteDimensional_cohomology_trivial_of_topologicalKrullDim_le_one K t₀ 1
  have : IsClosedImmersion p := p.isClosedImmersion_of_comp_eq_id e
  have : IsIso ((I.comap i).subschemeι ≫ C ↘ SpecOf K) := by
    rw [w]
    exact p.isIso_ker_subschemeι_comp e
  have c := rational_cartier (K:=K) (I:=I.comap i) ⟨p,e,w⟩
  have v : LineBundleClass.mk (lineOn i (withPole b)) =
      (LineBundleClass.mk c.toInvertibleSheaf)⁻¹ := by
    unfold lineOn
    rw [← LineBundleClass.pullback_mk]
    exact (LineBundleClass.pullback_inv i _).trans (congrArg Inv.inv
      (b.pullback_mk_toInvertibleSheaf c))
  rw [← eulerDegree_mk,pole_restriction,v,eulerDegree_pow_of_isIntegral,
    eulerDegree_inv_of_isIntegral,eulerDegree_mk,
    c.eulerDegree_toInvertibleSheaf_eq_neg_one_of_isIso K _,neg_neg,mul_one]
end

section
/-! I, §7.1. Sections of the nth pole line can see the two-pointed chains only through constants. -/
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.Copies EPI.Incidence.Coble.BlowCenter
open EPI.Incidence.Coble.BlowBase EPI.Incidence.Coble.LocalDisk
open EPI.Incidence.Coble.RelativeCurve EPI.Incidence.Coble.Bridge EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.ProjectiveMarks EPI.Incidence.Coble.FastCurve
open EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.FiberEquation
open ModifiedCentre (gentleStrict swiftStrict actual_swift_strict_cartier actual_swift_model_conormal)
open Thickness (diskMap baseMap)
open ActualSecondGeometry TwoWeights TwoWeights.Applications
open EPIOneMarkedRees Hartogs
attribute [local instance] overClosed Hartogs.over
attribute [local instance 2100] Field.toCommRing
variable [CharZero K] [IsAlgClosed K]
    {e : FieldOfDefinition →+* K} {v : Ten → Geometric K × Geometric K}
    {f s : Bin (Geometric K)} {T : FastContacts.Family e v f}
    {μ : Geometric K} {V : Cover T (μ • s)}
    {W : Ten → Fin 2 → PowerSeries K} {t : BlowBase.central e ⟶ Surface W}
    {a : FiberEquation.Complete V W}
    {h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t}
    {A : MarkedRows v f s}
open SpecialUnion (swiftPiece)
open ModifiedCentre (Old)
open CenterMeet
variable {P : Fin 2 → Geometric K} {y : Input → PowerSeries K}
open SpecialUnion (special swiftBridge)
open EPI.FastChain.LineCover (origin)
open IsLocalRing
variable {σ : SpecOf (PowerSeries K) ⟶ (swiftStrict V t).subscheme}
open FastContacts RulingPoint TauCeti.AlgebraicGeometry.Chow
open EPI.Mixed EPI.Elliptic
open EPI.FastChain (bigLoop smallLoop stretch along across dot)
variable {ψ : Fin 11 → ((FiberEquation.center V).subscheme ⟶ AlphaActualSecond V t)}
    {θ : (FiberEquation.center V).subscheme ⟶ AlphaActualSecond V t}
open SpecialUnion (parametrization)
open EPI.FastChain.LineCover (origin_closed principal_mark)
variable (x : MarkedFamily A a h) (g : Diagram a h ψ θ)
attribute [local instance] CurveEuler.groundOver
open ProjCoordinates (space ground)
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology)

include x g in
theorem pole_profile (n : ℕ) :
    let _ : (space K 1).Over (SpecOf K) := ⟨ground K 1⟩
    let L := poleLine x.markedCartier n
    (∃ i : space K 1 ⟶ (swiftStrict V t).subscheme, IsClosedImmersion i ∧
      i ≫ (swiftStrict V t).subschemeι = swiftPiece a h (OldNodes.position none) ∧
      (lineOn i L).eulerDegree K = n) ∧
    ∀ (B : Vertex), B ≠ lineV →
      ∀ i : (actualSwiftVertexIdeal a h ψ B).subscheme ⟶ (swiftStrict V t).subscheme,
        i ≫ (swiftStrict V t).subschemeι = (actualSwiftVertexIdeal a h ψ B).subschemeι →
          LineBundleClass.mk (lineOn i L) = 1 := by
  intro b L
  let : (space K 1).Over (SpecOf K) := b
  constructor
  · obtain ⟨i,ci,h₀,_,v,q⟩ := root_curve x g
    have : IsIntegral (LineScheme.line K) := LineScheme.integral K
    have : IsIntegral (space K 1) := IsIntegral.of_isIso (ProjCoordinates.canonical K)
    have : SmoothOfRelativeDimension 1 ((space K 1) ↘ SpecOf K) := ProperBridge.smooth_space K 1
    have : IsProper ((space K 1) ↘ SpecOf K) := ProjCoordinates.proper K 1
    exact ⟨i,ci,h₀,pole_degree x.markedCartier n i _ v q⟩
  intro B u i d
  rw [show L = poleLine x.markedCartier n from rfl,pole_restriction,
    (internal_trivial x g B u i d).2,one_pow]
end

end
end EPI.Incidence.Coble.AlgebraicGerm.FastModel
