import EPIPaperICommonThicknessAmbientIdeals

/-! I, §7.1. Retain the original root and transport all ordinary crossings including their labelling. -/

namespace EPI.FastChain.Thickness
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory IsLocalRing
open scoped AlgebraicGeometry
open TauCeti.AlgebraicGeometry
universe u
variable {K : Type u} [Field K] {E X Y : Scheme.{u}}

section
/-! I, §7.1. Realize each labelled attachment on the original surface with the same ambient point. -/
open EPI.Incidence.Marked (Label)
open EPI.Incidence.Coble.FastContacts
open Scheme.IdealSheafData
open Plumbing TopologicalSpace
open EPI.Incidence.Coble.Thickness (time time0 parameter)
open EPI.Incidence.Coble.Hypersurface (principal)
open EPI.Incidence.Coble.TwoBranches (stalk_finite support_range)
variable {D : Scheme.{u}} {ι : X ⟶ D}
variable {j : Vertex → (E ⟶ X)} {q : Label → (Spec (.of K) ⟶ D)}

structure Incidence (ι : X ⟶ D) (j : Vertex → (E ⟶ X))
    (q : Label → (Spec (.of K) ⟶ D)) : Prop where
  closed : ∀ v, IsClosedImmersion (j v)
  rational : ∀ α, IsClosedImmersion (q α)
  separate : Pairwise (fun α β => (q α).ker ⊔ (q β).ker = ⊤)
  joined : ∀ {α v w}, joins α v w → (j v ≫ ι).ker ⊔ (j w ≫ ι).ker = (q α).ker
  disjoint : ∀ {v w}, v ≠ w → (¬ ∃ α, joins α v w) →
    (j v ≫ ι).ker ⊔ (j w ≫ ι).ker = ⊤

theorem one_point (f : Spec (.of K) ⟶ D) [IsClosedImmersion f] :
    (f.ker.support : Set D) = {f (closedPoint K)} := by
  rw [support_range]
  ext x
  constructor
  · rintro ⟨t,rfl⟩
    rw [Subsingleton.elim t (closedPoint K)]
    rfl
  rintro rfl
  exact ⟨_,rfl⟩

namespace Incidence
variable (s : Incidence ι j q)

include s in
theorem distinct : Function.Injective (fun α => q α (closedPoint K)) := by
  intro α β e
  by_contra h
  have m : q α (closedPoint K) ∈ ((q α).ker ⊔ (q β).ker).support := by
    rw [support_sup]
    exact ⟨(q α).range_subset_ker_support ⟨_,rfl⟩,(q β).range_subset_ker_support ⟨_,e.symm⟩⟩
  rw [s.separate h,support_top] at m
  exact m

include s in
theorem lift [IsClosedImmersion ι] (α : Label) : ∃ x, ι x = q α (closedPoint K) := by
  have := s.closed
  let v : Vertex := Sum.inl (oldEnd α)
  let w : Vertex := Sum.inr (bridgeEnd α)
  have h : q α (closedPoint K) ∈ ((j v ≫ ι).ker ⊔ (j w ≫ ι).ker).support := by
    rw [s.joined (α:=α) (.inl ⟨rfl,rfl⟩)]
    exact (q α).range_subset_ker_support ⟨_,rfl⟩
  rw [support_sup] at h
  obtain ⟨p,hp⟩ := (support_range (j v ≫ ι)).le h.1
  exact ⟨j v p,hp⟩

end Incidence
end

section
/-! I, §7.1. Transfer all incidence and ordinary local equations from the ambient blowup to the original regular surface. -/
open EPI.Incidence.Marked (Label)
open EPI.Incidence.Coble.FastContacts
open Scheme.IdealSheafData
open Plumbing TopologicalSpace
open EPI.Incidence.Coble.Thickness (time time0 parameter)
open EPI.Incidence.Coble.Hypersurface (principal)
open EPI.Incidence.Coble.TwoBranches (stalk_finite support_range)
variable {D : Scheme.{u}} {ι : X ⟶ D}
variable {j : Vertex → (E ⟶ X)} {q : Label → (Spec (.of K) ⟶ D)}
variable [IsClosedImmersion ι]

theorem Incidence.realize (s : Incidence ι j q)
    (p : D ⟶ Spec (.of (PowerSeries K)))
    (eq : ι.ker ⊔ (principal (PowerSeries.X : PowerSeries K)).comap p =
      ⨅ v, (j v ≫ ι).ker)
    (nodes : ∀ α, ∀ x : X, ι x = q α (closedPoint K) →
      ∃ a b : X.presheaf.stalk x, a*b = time (ι ≫ p) x ∧ Ideal.span {a,b} = maximalIdeal _) :
    ∃ d : Configuration E (ι ≫ p), d.line = j ∧
      ∀ α, ι (d.cut α) = q α (closedPoint K) := by
  have := s.closed
  have := s.rational
  choose cut hc using s.lift
  have inj := ι.isClosedEmbedding.injective
  refine ⟨⟨j,s.closed,cut,?_,?_,?_,?_,recover_all j p eq,?_⟩,rfl,hc⟩
  · intro α β e
    exact s.distinct ((hc α).symm.trans ((congrArg ι e).trans (hc β)))
  · intro α
    have h : IsClosed ({q α (closedPoint K)} : Set D) := by
      rw [← one_point]
      exact (q α).ker.support.isClosed
    have b : ι ⁻¹' {q α (closedPoint K)} = {cut α} := by
      rw [← hc]
      exact Set.ext fun z => inj.eq_iff
    exact b ▸ h.preimage ι.continuous
  · intro α v w h
    rw [effective_range (ι:=ι),effective_range (ι:=ι)]
    have m : ι (cut α) ∈ ((j v ≫ ι).ker ⊔ (j w ≫ ι).ker).support := by
      rw [s.joined h,hc]
      exact (q α).range_subset_ker_support ⟨_,rfl⟩
    rw [support_sup] at m
    exact m
  · intro v w h x hv hw
    have m : ι x ∈ ((j v ≫ ι).ker ⊔ (j w ≫ ι).ker).support := by
      rw [support_sup]
      exact ⟨(effective_range _ _).mp hv,(effective_range _ _).mp hw⟩
    by_cases z : ∃ α, joins α v w
    · obtain ⟨α,e⟩ := z
      rw [s.joined e,← SetLike.mem_coe,one_point,Set.mem_singleton_iff] at m
      exact ⟨α,e,inj (m.trans (hc α).symm)⟩
    rw [s.disjoint h z,support_top] at m
    exact False.elim m
  intro α
  obtain ⟨a,b,m,v⟩ := nodes α _ (hc α)
  exact ⟨a,b,(time_at_base _ _).trans m.symm,v.symm⟩
end

section
/-! I, §7.1. Parametrize every internal component by the same line and keep the prescribed root immersion. -/
open EPI.Incidence.Marked (Label)
open EPI.Incidence.Coble.FastContacts
open Scheme.IdealSheafData
open Plumbing TopologicalSpace
open EPI.Incidence.Coble.Thickness (time time0 parameter)
open EPI.Incidence.Coble.Hypersurface (principal)
open EPI.Incidence.Coble.TwoBranches (stalk_finite support_range)
variable {D : Scheme.{u}} {ι : X ⟶ D}
variable {j : Vertex → (E ⟶ X)} {q : Label → (Spec (.of K) ⟶ D)}
variable [IsClosedImmersion ι]
open EPI.Incidence.Coble.AlgebraicGerm.FastModel (ker_below)

theorem realize_lines (F : Vertex → D.IdealSheafData)
    (le : ∀ v, ι.ker ≤ F v) (root : E ⟶ X) [IsClosedImmersion root]
    (eq : (root ≫ ι).ker = F lineV)
    (lines : ∀ v, v ≠ lineV → Nonempty (E ≅ (F v).subscheme)) :
    ∃ j : Vertex → (E ⟶ X), j lineV = root ∧
      (∀ v, IsClosedImmersion (j v)) ∧ ∀ v, (j v ≫ ι).ker = F v := by
  have h (v : Vertex) : ∃ l : E ⟶ X, (v = lineV → l = root) ∧
      IsClosedImmersion l ∧ (l ≫ ι).ker = F v := by
    by_cases b : v = lineV
    · subst v
      exact ⟨root,fun _ => rfl,inferInstance,eq⟩
    obtain ⟨e⟩ := lines v b
    let m := e.hom ≫ (F v).subschemeι
    have p : m.ker = F v := by
      have l := ker_below (F v).subschemeι e.hom
      rw [ker_subschemeι] at l
      have r := ker_below m e.inv
      rw [show e.inv ≫ m = (F v).subschemeι from e.inv_hom_id_assoc _,ker_subschemeι] at r
      exact le_antisymm r l
    let l := IsClosedImmersion.lift ι m ((le v).trans p.ge)
    have f : l ≫ ι = m := IsClosedImmersion.lift_fac _ _ _
    have : IsClosedImmersion (l ≫ ι) := by rw [f];unfold m;infer_instance
    exact ⟨l,fun z => (b z).elim,IsClosedImmersion.of_comp _ ι,by rw [f,p]⟩
  choose j hj using h
  exact ⟨j,(hj _).1 rfl,fun v => (hj v).2.1,fun v => (hj v).2.2⟩
end

end
end EPI.FastChain.Thickness
