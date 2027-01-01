import EPIPaperICommonDescentHorizontalLift
import EPIPaperICommonThicknessLabelledPowers

/-! I, §7.2. A section avoids the crossings. Reading both orders on its component identifies the graph position. -/

namespace EPI.FastChain.Descent
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
open IsLocalRing EPI.Incidence.Coble.TwistedNode
universe u
variable {K : Type u} [Field K] {R Z Y : Scheme.{u}}
open Scheme.IdealSheafData Specialization
variable {i : Z ⟶ Y} {π : Y ⟶ Spec (.of (PowerSeries K))} {b : Z ⟶ Spec (.of K)}
open Plumbing

section
/-! I, §7.2. A section reads the base parameter with multiplicity exactly one. -/
open Thickness
variable {σ : Spec (.of (PowerSeries K)) ⟶ Y} {y : Y}

theorem time_on_section (w : σ ≫ π = 𝟙 _) (e : σ (closedPoint (PowerSeries K)) = y)
    (a : PowerSeries K) :
    Completion.pull σ e (atBase π y a) = a := by
  subst y
  have v (j : Spec (.of (PowerSeries K)) ⟶ Spec (.of (PowerSeries K)))
      (d : j = Spec.map (CommRingCat.ofHom (RingHom.id (PowerSeries K)))) :
      Scheme.stalkClosedPointTo j ((Spec (.of (PowerSeries K))).presheaf.germ ⊤ _ trivial
        ((Scheme.ΓSpecIso (.of (PowerSeries K))).inv a)) = a := by
    subst j
    erw [← ConcreteCategory.comp_apply,Scheme.germ_stalkClosedPointTo_Spec,
      ← ConcreteCategory.comp_apply,Iso.inv_hom_id_assoc]
    rfl
  have t := v (σ ≫ π) (w.trans (Spec.map_id _).symm)
  rw [Scheme.stalkClosedPointTo_comp] at t
  exact (congrArg (Scheme.stalkClosedPointTo σ)
    (π.germ_stalkMap_apply ⊤ (σ (closedPoint (PowerSeries K))) trivial
      ((Scheme.ΓSpecIso (.of (PowerSeries K))).inv a)).symm).trans t

theorem coordinate_bound (q : TauCeti.FormalCoordinate K) {k j : ℕ}
    (h : (PowerSeries.X : PowerSeries K)^k ∣ q.toPowerSeries^j) : k ≤ j := by
  obtain ⟨u,eu⟩ := h
  have e : (j:ℕ∞) = k + u.order := by
    rw [← PowerSeries.order_X_pow (R:=K) k,← PowerSeries.order_mul,← eu,
      PowerSeries.order_pow,q.order_toPowerSeries,nsmul_eq_mul,mul_one]
  exact_mod_cast (show (k:ℕ∞) ≤ j by rw [e]; exact le_self_add)
end

section
/-! I, §7.2. The section meets exactly one of the original components, away from every crossing. -/
open Thickness
variable {σ : Spec (.of (PowerSeries K)) ⟶ Y} {y : Y}
open EPI.Incidence.Marked (Label)
open EPI.Incidence.Coble.FastContacts
variable {E : Scheme.{u}} (C : Configuration E π)

theorem avoids_cut (w : σ ≫ π = 𝟙 _) (α : Label) :
    σ (closedPoint (PowerSeries K)) ≠ C.cut α := by
  intro k
  let r := Completion.pull σ k
  have : IsLocalHom r := arc_local k
  obtain ⟨a,b,e,h⟩ := C.ordinary α
  have t : (PowerSeries.X : PowerSeries K) = r a * r b := by
    rw [← map_mul,← e]
    exact (time_on_section w k _).symm
  have u : a ∈ maximalIdeal _ := h.symm ▸ (Ideal.subset_span (Set.mem_insert _ _))
  have v : b ∈ maximalIdeal _ := h.symm ▸ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
  rcases PowerSeries.irreducible_X.isUnit_or_isUnit t with s|s
  · exact u (isUnit_of_map_unit r a s)
  exact v (isUnit_of_map_unit r b s)

theorem single_component (w : σ ≫ π = 𝟙 _) :
    ∃! v : Vertex, σ (closedPoint (PowerSeries K)) ∈ Set.range (C.line v) := by
  let x := σ (closedPoint (PowerSeries K))
  have := C.closed
  have m : ∃ v : Vertex, x ∈ Set.range (C.line v) := by
    by_contra! h
    have k : Ideal.span {atBase π x PowerSeries.X} = ⊤ := by
      rw [C.central]
      exact top_unique (le_iInf fun v => ((C.line v).stalkIdeal_ker_eq_top_of_notMem_range
        (h v)).ge)
    have t := (Ideal.span_singleton_eq_top.mp k).map (Completion.pull σ (show _ = x from rfl))
    rw [time_on_section w] at t
    exact PowerSeries.prime_X.not_isUnit t
  obtain ⟨v,hv⟩ := m
  refine ⟨v,hv,fun v' e => ?_⟩
  by_contra p
  obtain ⟨α,_,h⟩ := C.only p x e hv
  exact avoids_cut C w α h
end

section
/-! I, §7.2. A section sees at least the computed component order, already on finite jets. -/
open Thickness
open EPI.Incidence.Coble.FastContacts
variable {E X : Scheme.{u}} [IsIntegral E] [IsIntegral X] {c : X ⟶ Y}
    {π₀ : X ⟶ Spec (.of (PowerSeries K))} {σ : Spec (.of (PowerSeries K)) ⟶ X}
    {y : Y} {v : Vertex} {k N : ℕ}

theorem read_divides (C : Configuration E π₀) (w : σ ≫ π₀ = 𝟙 _)
    (a : c ≫ π = π₀) (z : (σ ≫ c) (closedPoint (PowerSeries K)) = y)
    (p : σ (closedPoint (PowerSeries K)) ∈ Set.range (C.line v))
    (d : Internal (C.line v) c (atBase π y PowerSeries.X))
    {g : Y.presheaf.stalk y} (u : d.Divides g k) :
    PowerSeries.X^k ∣ Completion.pull (σ ≫ c) z g := by
  obtain ⟨s,hs⟩ := p
  have m := single_component C w
  have r : RingHom.ker (fromPoint (C.line v) s rfl) =
      Ideal.span {atBase π₀ (C.line v s) PowerSeries.X} := by
    rw [at_self]
    exact C.off v s (fun j h t => h (m.unique (hs ▸ t) ⟨s,hs⟩))
  have e : c (C.line v s) = y := (congrArg c hs).trans z
  have t := d.local_dvd rfl e r (dvd_of_eq (from_base a e).symm) u
  have k := map_dvd (Completion.pull σ hs.symm) t
  rw [map_pow,time_on_section w,arc_comp] at k
  exact k

omit [IsIntegral E] [IsIntegral X] in
theorem high_precision {A : Type u} [CommRing A] [IsLocalRing A]
    {ρ : A →+* PowerSeries K} [IsLocalHom ρ] {u v : A} (d : k ≤ N)
    (g : u-v ∈ maximalIdeal A ^ N) (h : PowerSeries.X^k ∣ ρ v) :
    PowerSeries.X^k ∣ ρ u := by
  have j := local_power ρ g
  rw [map_sub,PowerSeries.maximalIdeal_eq_span_X,Ideal.span_singleton_pow,
    Ideal.mem_span_singleton] at j
  exact (dvd_sub_left h).mp ((pow_dvd_pow PowerSeries.X d).trans j)
end

section
/-! I, §7.2. Read both integral orders on the lifted graph. They force the oriented position. -/
open Thickness
open EPI.Incidence.Coble.FastContacts
variable {E X : Scheme.{u}} [IsIntegral E] [IsIntegral X] {c : X ⟶ Y}
    {π₀ : X ⟶ Spec (.of (PowerSeries K))} {σ : Spec (.of (PowerSeries K)) ⟶ X}
    {y : Y} {v : Vertex} {k N : ℕ}
variable {x : Z} [IsClosedImmersion i]
    {f g : Spec (.of (PowerSeries K)) ⟶ Z} {t : Completion.PairedAt x f g}
    {n j : ℕ} {ξ : K} {l : Lift i π t}
    {s : Uniformization (localBase π (i x)) (specializeAt i t) l.u l.v (n+1)}
    {h : IsPrimitiveRoot ξ (n+1)} [E.Over (Spec (.of K))] [IsLocallyNoetherian Y]

theorem Located.position (L : Located s h j)
    (C : Configuration E π₀) (a : Route n) (d : Measured C a c l)
    (w : σ ≫ π₀ = 𝟙 _) (r : c ≫ π = π₀) (e : σ ≫ c = L.σ)
    (hk : 0 < k) (v : k ≤ n) (b : j ≤ n)
    (p : σ (closedPoint (PowerSeries K)) ∈ Set.range (C.line (a.v k))) : k = j := by
  obtain ⟨_,T,u,_,g,g',m,m',P⟩ := d
  have t := T.inside k hk v
  have z : (σ ≫ c) (closedPoint (PowerSeries K)) = i x := by rw [e];exact L.hits
  have A {q : Y.presheaf.stalk (i x)} {a₀ : ℕ} (D : t.Divides q a₀) :
      PowerSeries.X^a₀ ∣ L.w.ρ (algebraMap _ (formalRing _) q) := by
    rw [← L.eval]
    have m : Internal (C.line (a.v k)) c (atBase π (i x) PowerSeries.X) := by
      rw [← u];exact t.toInternal
    have J := read_divides C w r z p m (g:=q) (k:=a₀) (by
      revert m
      rw [← u]
      intro
      exact D)
    have re (f : Spec (.of (PowerSeries K)) ⟶ Y) (eq : f = L.σ)
        (p : f (closedPoint (PowerSeries K)) = i x) :
        Completion.pull f p = Completion.pull L.σ L.hits := by subst f;rfl
    rw [re _ e z] at J
    exact J
  have : IsLocalHom L.w.ρ := IsLocalHom.of_surjective _ fun z => ⟨_,L.w.base z⟩
  have U := high_precision (show k ≤ n+2 by omega) m (A (P k hk v).1)
  have V := high_precision (show n+1-k ≤ n+2 by omega) m' (A (P k hk v).2.2.1)
  rw [L.w.u] at U
  rw [L.w.v] at V
  have := coordinate_bound s.q U
  have := coordinate_bound s.q V
  omega
end

end
end EPI.FastChain.Descent
