import EPIPaperICommonDescentReadPosition

/-! I, §7.2. A graph over either of the two actual nodes meets precisely the component indicated by its oriented exponent. -/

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
/-! I, §7.2. A graph over either node meets an internal component. -/
open Thickness Coordinate
open EPI.Incidence.Coble.FastContacts
open EPI.Incidence.Coble.AlgebraicGerm.FastModel
variable {E X : Scheme.{u}} {c : X ⟶ Y} {π₀ : X ⟶ Spec (.of (PowerSeries K))}
    {σ : Spec (.of (PowerSeries K)) ⟶ X} {C : Configuration E π₀}
    {ρ : E ⟶ Spec (.of K)} {m : Spec (.of K) ⟶ E}
    {D : FourPoint ρ m b} {x : Z} [IsClosedImmersion i]

open scoped Fin.CommRing in
theorem internal_routes (v : Vertex) (e : v ≠ lineV) :
    (∃ k, 0 < k ∧ k ≤ 15 ∧ v = longRoute.v k) ∨
    (∃ k, 0 < k ∧ k ≤ 5 ∧ v = shortRoute.v k) := by
  rcases all_vertices v with ⟨k,rfl⟩|⟨k,rfl⟩
  · have h : k ≠ 0 := fun r => e (r ▸ (show longVertices (0 : Fin 16) = lineV from rfl))
    left
    refine ⟨k.val,by omega,by omega,?_⟩
    change longVertices k = longVertices (Nat.cast k.val : Fin 16)
    rw [Fin.cast_val_eq_self]
  have h : k ≠ 0 := fun r => e (r ▸ (show shortVertices (0 : Fin 6) = lineV from rfl))
  right
  refine ⟨k.val,by omega,by omega,?_⟩
  change shortVertices k = shortVertices (Nat.cast k.val : Fin 6)
  rw [Fin.cast_val_eq_self]

theorem misses_root (s : Identified C c i D) (w : σ ≫ π₀ = 𝟙 _)
    (a : (σ ≫ c) (closedPoint (PowerSeries K)) = i x) (e : x ∉ D.O) :
    σ (closedPoint (PowerSeries K)) ∉ Set.range (C.line lineV) := by
  rintro ⟨p,j⟩
  have u : D.ν p = x := by
    apply i.isClosedEmbedding.injective
    have v : c (C.line lineV p) = i (D.ν p) := congrArg (fun g : E ⟶ Y => g p) s.root
    exact v.symm.trans ((congrArg c j).trans a)
  apply e
  rw [← u]
  refine (D.ends p).mpr fun j' r => ?_
  exact avoids_cut C w _ (j.symm.trans ((congrArg (C.line lineV) r).trans (s.labels j')))
end

section
/-! I, §7.2. The two distinct image points distinguish the two chains. -/
open Thickness Coordinate
open EPI.Incidence.Coble.FastContacts
open EPI.Incidence.Coble.AlgebraicGerm.FastModel
variable {E X : Scheme.{u}} {c : X ⟶ Y} {π₀ : X ⟶ Spec (.of (PowerSeries K))}
    {σ : Spec (.of (PowerSeries K)) ⟶ X} {C : Configuration E π₀}
    {ρ : E ⟶ Spec (.of K)} {m : Spec (.of K) ⟶ E}
    {D : FourPoint ρ m b} {x : Z} [IsClosedImmersion i]

theorem route_of_section (s : Identified C c i D) (w : σ ≫ π₀ = 𝟙 _)
    (a : (σ ≫ c) (closedPoint (PowerSeries K)) = i x) (e : x ∉ D.O) :
    (x = Reciprocal.longPoint D ∧ ∃ k, 0 < k ∧ k ≤ 15 ∧
      σ (closedPoint (PowerSeries K)) ∈ Set.range (C.line (longRoute.v k))) ∨
    (x = Reciprocal.shortPoint D ∧ ∃ k, 0 < k ∧ k ≤ 5 ∧
      σ (closedPoint (PowerSeries K)) ∈ Set.range (C.line (shortRoute.v k))) := by
  have t (j : Fin 4) : c (C.cut (EPI.Incidence.Coble.AlgebraicGerm.FastModel.ends j)) = i (D.ν (D.q j (closedPoint K))) := by
    rw [← s.labels]
    exact congrArg (fun f : E ⟶ Y => f (D.q j (closedPoint K))) s.root
  obtain ⟨v,⟨p,hp⟩,_⟩ := single_component C w
  rcases internal_routes v (fun z => misses_root s w a e (z ▸ ⟨p,hp⟩)) with
    ⟨k,l,r,rfl⟩|⟨k,l,r,rfl⟩
  · refine Or.inl ⟨i.isClosedEmbedding.injective ?_,k,l,r,p,hp⟩
    exact a.symm.trans ((congrArg c hp.symm).trans
      (C.components_over longRoute s.collapsed (t 0) k l r p))
  refine Or.inr ⟨i.isClosedEmbedding.injective ?_,k,l,r,p,hp⟩
  exact a.symm.trans ((congrArg c hp.symm).trans
    (C.components_over shortRoute s.collapsed (t 2) k l r p))
end

section
/-! I, §7.2. The two attached loops remember their orientations. -/
open Thickness Coordinate
open EPI.Incidence.Coble.FastContacts
open EPI.Incidence.Coble.AlgebraicGerm.FastModel
variable {E X : Scheme.{u}} {c : X ⟶ Y} {π₀ : X ⟶ Spec (.of (PowerSeries K))}
    {σ : Spec (.of (PowerSeries K)) ⟶ X} {C : Configuration E π₀}
    {ρ : E ⟶ Spec (.of K)} {m : Spec (.of K) ⟶ E}
    {D : FourPoint ρ m b} {x : Z} [IsClosedImmersion i]
open Reciprocal
variable {n : ℕ}

inductive OverPath (D : FourPoint ρ m b) : {n : ℕ} → Z → Route n → Prop where
  | long : OverPath D (longPoint D) longRoute
  | short : OverPath D (shortPoint D) shortRoute

theorem OverPath.meets {a : Route n} (q : OverPath D x a)
    (s : Identified C c i D) (w : σ ≫ π₀ = 𝟙 _)
    (e : (σ ≫ c) (closedPoint (PowerSeries K)) = i x) :
    ∃ k, 0 < k ∧ k ≤ n ∧ σ (closedPoint (PowerSeries K)) ∈ Set.range (C.line (a.v k)) := by
  cases q
  · have g := route_of_section s w e (fun h => ((D.mem _).mp h).1 rfl)
    exact (g.resolve_right (fun u => D.distinct u.1)).2
  have g := route_of_section s w e (fun h => ((D.mem _).mp h).2 rfl)
  exact (g.resolve_left (fun u => D.distinct u.1.symm)).2
end

section
/-! I, §7.2. An actual lift of the graph with exponent j meets precisely the j-th component. -/
open Thickness Coordinate
open EPI.Incidence.Coble.FastContacts
open EPI.Incidence.Coble.AlgebraicGerm.FastModel
variable {E X : Scheme.{u}} {c : X ⟶ Y} {π₀ : X ⟶ Spec (.of (PowerSeries K))}
    {σ : Spec (.of (PowerSeries K)) ⟶ X} {C : Configuration E π₀}
    {ρ : E ⟶ Spec (.of K)} {m : Spec (.of K) ⟶ E}
    {D : FourPoint ρ m b} {x : Z} [IsClosedImmersion i]
open Reciprocal
variable {n : ℕ}
variable [IsIntegral E] [IsIntegral X] {f g : Spec (.of (PowerSeries K)) ⟶ Z} {t : Completion.PairedAt x f g}
    {j : ℕ} {ξ : K} {l : Lift i π t}
    {s : Uniformization (localBase π (i x)) (specializeAt i t) l.u l.v (n+1)}
    {h : IsPrimitiveRoot ξ (n+1)} [E.Over (Spec (.of K))] [IsLocallyNoetherian Y]

theorem Located.component (L : Located s h j) {a : Route n} (p : OverPath D x a)
    (F : Identified C c i D) (d : Measured C a c l)
    (r : c ≫ π = π₀) (e : σ ≫ c = L.σ) (b : j ≤ n) :
    ∀ v : Vertex, σ (closedPoint (PowerSeries K)) ∈ Set.range (C.line v) ↔ v = a.v j := by
  have w : σ ≫ π₀ = 𝟙 _ := by rw [← r,← Category.assoc,e,L.base]
  obtain ⟨k,u,v,t⟩ := p.meets F w (by rw [e]; exact L.hits)
  have z := L.position C a d w r e u v b t
  subst k
  intro v
  exact ⟨fun t' => (single_component C w).unique t' t,fun q => q.symm ▸ t⟩
end

end
end EPI.FastChain.Descent
