import EPIPaperICommonFastModelGraphCharacters

/-! I, §7.2. A horizontal section through a single rational component is Cartier and cuts out one rational point there, with trivial restriction elsewhere. -/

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
open Scheme.Modules CategoryTheory.Limits MonoidalCategory
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology)
open BiranII.NativeClosedLineDiagram BiranII.NativeClosedLineSourceIso
open EPI.NativeBinaryClosedUnionHOne
variable {X Y Z C S : Scheme.{u}} {I J : X.IdealSheafData}
open TauCeti (tensorPow)
open CategoryTheory.Functor MonoidalCategory
variable (j : Y ⟶ X) {M N : X.Modules} {L : InvertibleSheaf X}

section
/-! I, §7.2. Factor the closed point through its labelled rational component. -/
open ProjCoordinates (space ground)
open IsLocalRing
open EPI.FastChain.LineCover (origin origin_closed principal_mark)

theorem closed_factor (i : Z ⟶ X) [IsClosedImmersion i] (p : Spec (.of K) ⟶ X)
    (h : p (closedPoint K) ∈ i.ker.support) :
    ∃ s : Spec (.of K) ⟶ Z, s ≫ i = p := by
  have e : i.ker ≤ p.ker := by
    rw [le_ker_iff_comap_eq_bot,← support_eq_top_iff,support_comap]
    apply top_unique
    intro q _
    change p q ∈ i.ker.support
    rw [Subsingleton.elim q (closedPoint K)]
    exact h
  exact ⟨_,IsClosedImmersion.lift_fac i p e⟩

theorem line_param [X.Over (Spec (.of K))] (h : RationalLine K I) :
    ∃ l : space K 1 ⟶ X, IsClosedImmersion l ∧ l.ker = I ∧
      l ≫ X ↘ Spec (.of K) = ground K 1 := by
  obtain ⟨e,v⟩ := h
  let f := (CurveEuler.standard K).hom ≫ e.inv
  refine ⟨f ≫ I.subschemeι,inferInstance,?_,?_⟩
  · rw [Scheme.Hom.ker_comp_of_isIso,ker_subschemeι]
  rw [Category.assoc,← v]
  unfold f
  rw [Category.assoc,e.inv_hom_id_assoc,CurveEuler.standard_ground]
end

section
/-! I, §7.2. A section through the isolated part of a rational component is Cartier on the regular family. -/
open ProjCoordinates (space ground)
open IsLocalRing
open EPI.FastChain.LineCover (origin origin_closed principal_mark)
variable {π : Z ⟶ Spec (.of (PowerSeries K))} {a : Y ⟶ Z} {p : Y ⟶ Spec (.of K)}
    {σ : Spec (.of (PowerSeries K)) ⟶ Z} {i : Z ⟶ X}

theorem transverse_cartier [CharZero K] [Flat π] [IsProper π] [IsClosedImmersion i]
    [TauCeti.AlgebraicGeometry.IsRegular Z] [X.Over (Spec (.of K))]
    (w : σ ≫ π = 𝟙 _) (q : IsPullback a p π (origin K))
    (d : X ⟶ Spec (.of (PowerSeries K))) (u : X ↘ Spec (.of K) = d ≫ CurveEuler.fieldMap K)
    (e : p = a ≫ i ≫ X ↘ Spec (.of K)) (h : RationalLine K I)
    (k : (a ≫ i).ker = I ⊓ J)
    (meet : (origin K ≫ σ ≫ i) (closedPoint K) ∈ I.support)
    (off : (origin K ≫ σ ≫ i) (closedPoint K) ∉ J.support) :
    σ.ker.IsEffectiveCartier := by
  obtain ⟨l,c,r,b⟩ := line_param h
  rw [u] at b e
  rw [← r] at meet k
  obtain ⟨v,f⟩ := closed_factor l _ meet
  rw [← f] at off
  obtain ⟨_,z,s,_⟩ := chart q i l k d b e v f off
  exact (principal_mark w z z).1
end

section
/-! I, §7.2. The restricted graph divisor is a single rational point scheme-theoretically. -/
open ProjCoordinates (space ground)
open IsLocalRing
open EPI.FastChain.LineCover (origin origin_closed principal_mark)
variable {π : Z ⟶ Spec (.of (PowerSeries K))} {a : Y ⟶ Z} {p : Y ⟶ Spec (.of K)}
    {σ : Spec (.of (PowerSeries K)) ⟶ Z} {i : Z ⟶ X}
variable [IsClosedImmersion i] [X.Over (Spec (.of K))]

theorem transverse_point [IsSeparated π] (w : σ ≫ π = 𝟙 _)
    (q : IsPullback a p π (origin K)) (e : p = a ≫ i ≫ X ↘ Spec (.of K))
    (u : C ⟶ Z) [IsClosedImmersion u] (k : (a ≫ i).ker ≤ (u ≫ i).ker)
    (meet : (origin K ≫ σ ≫ i) (closedPoint K) ∈ (u ≫ i).ker.support) :
    ∃ z : Spec (.of K) ⟶ C, z ≫ (u ≫ i) ≫ X ↘ Spec (.of K) = 𝟙 _ ∧
      σ.ker.comap u = z.ker := by
  have : IsClosedImmersion (origin K) :=
    IsClosedImmersion.spec_of_surjective _ PowerSeries.constantCoeff_surj
  have : IsClosedImmersion a := MorphismProperty.of_isPullback q.flip inferInstance
  let f := IsClosedImmersion.lift (a ≫ i) (u ≫ i) k
  have m : f ≫ a = u := (cancel_mono i).mp (by
    rw [Category.assoc]; exact IsClosedImmersion.lift_fac _ _ _)
  have d : f ≫ p = (u ≫ i) ≫ X ↘ Spec (.of K) := by
    rw [e,← Category.assoc,m,Category.assoc]
  have F : u ≫ π = ((u ≫ i) ≫ X ↘ Spec (.of K)) ≫ origin K := by
    rw [← d,← m,Category.assoc,q.w,Category.assoc]
  obtain ⟨z,h⟩ := closed_factor (u ≫ i) _ meet
  have t : z ≫ u = origin K ≫ σ := (cancel_mono i).mp (by
    rw [Category.assoc,Category.assoc]; exact h)
  have := σ.isClosedImmersion_of_comp_eq_id w
  obtain ⟨b,c⟩ := through_subcurve w F t
  exact ⟨z,b,(ker_eq_comap_of_isPullback _ c).symm⟩
end

section
/-! I, §7.2. Euler degree one on the actual component hit by the section. -/
open ProjCoordinates (space ground)
open IsLocalRing
open EPI.FastChain.LineCover (origin origin_closed principal_mark)
variable {π : Z ⟶ Spec (.of (PowerSeries K))} {a : Y ⟶ Z} {p : Y ⟶ Spec (.of K)}
    {σ : Spec (.of (PowerSeries K)) ⟶ Z} {i : Z ⟶ X}
variable [IsClosedImmersion i] [X.Over (Spec (.of K))]
open TauCeti.AlgebraicGeometry.Chow

theorem degree_of_hit [IsSeparated π] (w : σ ≫ π = 𝟙 _)
    (q : IsPullback a p π (origin K)) (e : p = a ≫ i ≫ X ↘ Spec (.of K))
    (d : σ.ker.IsEffectiveCartier) (h : RationalLine K I)
    (u : I.subscheme ⟶ Z) [IsClosedImmersion u] (m : u ≫ i = I.subschemeι)
    (k : (a ≫ i).ker ≤ I)
    (meet : (origin K ≫ σ ≫ i) (closedPoint K) ∈ I.support) :
    let _ : I.subscheme.Over (Spec (.of K)) := ⟨I.subschemeι ≫ X ↘ Spec (.of K)⟩
    (lineOn u (withPole d)).eulerDegree K = 1 := by
  intro
  obtain ⟨z,hz,r⟩ := transverse_point w q e u (by rw [m,ker_subschemeι];exact k)
    (by rw [m,ker_subschemeι];exact meet)
  rw [m] at hz
  obtain ⟨E,hE⟩ := h
  change E.hom ≫ projectiveLine K ↘ Spec (.of K) = I.subscheme ↘ Spec (.of K) at hE
  let : E.hom.IsOver (Spec (.of K)) := (Scheme.Hom.isOver_iff _).mpr hE
  let : IsProper (I.subscheme ↘ Spec (.of K)) := by rw [← hE];infer_instance
  let : SmoothOfRelativeDimension 1 (I.subscheme ↘ Spec (.of K)) :=
    E.smoothOfRelativeDimension_one_of_projectiveLine
  have : IsIntegral I.subscheme := IsIntegral.of_isIso E.inv
  have t := pole_degree (K:=K) d 1 u z hz r
  rw [← eulerDegree_mk,pole_restriction,pow_one,eulerDegree_mk,Nat.cast_one] at t
  exact t
end

section
/-! I, §7.2. The graph restricts to the trivial line on every other component, including the root. -/
open ProjCoordinates (space ground)
open IsLocalRing
open EPI.FastChain.LineCover (origin origin_closed principal_mark)
variable {π : Z ⟶ Spec (.of (PowerSeries K))} {a : Y ⟶ Z} {p : Y ⟶ Spec (.of K)}
    {σ : Spec (.of (PowerSeries K)) ⟶ Z} {i : Z ⟶ X}
variable [IsClosedImmersion i] [X.Over (Spec (.of K))]
open TauCeti.AlgebraicGeometry.Chow

omit [X.Over (Spec (.of K))] in
theorem class_of_miss [IsSeparated π] (w : σ ≫ π = 𝟙 _)
    (d : σ.ker.IsEffectiveCartier)
    (u : C ⟶ Z) [IsClosedImmersion u]
    (miss : (origin K ≫ σ ≫ i) (closedPoint K) ∉ (u ≫ i).ker.support) :
    σ.ker.comap u = ⊤ ∧ LineBundleClass.mk (lineOn u (withPole d)) = 1 := by
  have := σ.isClosedImmersion_of_comp_eq_id w
  apply missed_line d u (j:=i) rfl
  apply (comap_eq_top_iff _ _).mpr
  apply Scheme.preimage_eq_top_of_closedPoint_mem
  rw [← origin_closed]
  exact miss

omit [X.Over (Spec (.of K))] in
theorem degree_of_miss [IsSeparated π] [C.Over (Spec (.of K))]
    (w : σ ≫ π = 𝟙 _) (d : σ.ker.IsEffectiveCartier)
    (u : C ⟶ Z) [IsClosedImmersion u]
    (miss : (origin K ≫ σ ≫ i) (closedPoint K) ∉ (u ≫ i).ker.support) :
    (lineOn u (withPole d)).eulerDegree K = 0 := by
  rw [← eulerDegree_mk,(class_of_miss w d u miss).2,eulerDegree_one]
end

end
end EPI.Incidence.Coble.AlgebraicGerm.FastModel
