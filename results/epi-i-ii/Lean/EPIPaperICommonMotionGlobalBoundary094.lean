import EPIPaperICommonNormalDirectionsBoundaryOne094
import EPIClosedDirectBoundary
import EPIPaperICommonNormalDirectionsLogExact094

/-! I 2.6. The KS boundary by local vertical corrections and a single global field. -/

namespace EPI.Incidence.PlaneMotion
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualNormalConnecting EPI.ExtRow
open EPI.Incidence.NormalDirections.Tangent
open scoped AlgebraicGeometry Classical
universe u
variable {X : Scheme.{u}} {T A L V : X.Modules}

section
/-! Paper I, Proposition 2.6. Comparing the boundary from velocities with the KS class. -/
variable (j : T ⟶ A) [Mono j]

/-- The differential quotient detects the KS class after passing to
the cokernel. The map on the entire family need only agree with the
centre velocities modulo vertical tangent fields. -/
theorem moving_boundary (D : ExtRow T (unitLine X)) (f : D.E ⟶ A)
    (v : unitLine X ⟶ cokernel j) (left : D.i ≫ f = j)
    (right : f ≫ cokernel.π j = D.p ≫ v) :
    boundaryOne D =
      cohomologyδ (TauCeti.cokernelSequence_shortExact j) 0 1 rfl (element v) := by
  let φ : D.sc ⟶ ShortComplex.cokernelSequence j :=
    ShortComplex.homMk (𝟙 T) f v ((Category.id_comp j).trans left.symm) right
  have h := cohomologyδ_naturality D.short (TauCeti.cokernelSequence_shortExact j)
    φ 0 1 rfl (element (𝟙 (unitLine X)))
  have a : cohomologyMap (𝟙 T) 1 (boundaryOne D) =
      cohomologyδ (TauCeti.cokernelSequence_shortExact j) 0 1 rfl
        (cohomologyMap v 0 (element (𝟙 (unitLine X)))) := h
  rw [cohomologyMap_id,map_element,Category.id_comp] at a
  exact a

variable (l : L ⟶ T) (r : A ⟶ V) (zero : (l ≫ j) ≫ r = 0)
  (h : (ShortComplex.mk (l ≫ j) r zero).ShortExact)

omit [Mono j] in
include h in
theorem velocity_quotient : ∃ q : V ⟶ cokernel j, r ≫ q = cokernel.π j := by
  obtain ⟨a,ha⟩ := CokernelCofork.IsColimit.desc' h.gIsCokernel (cokernel.π j)
    (show (l ≫ j) ≫ cokernel.π j = 0 by rw [Category.assoc,cokernel.condition,comp_zero])
  exact ⟨a,ha⟩

include h in
theorem velocity_boundary (q : V ⟶ cokernel j) (eq : r ≫ q = cokernel.π j)
    (z : Cohomology V 0) :
    cohomologyMap l 1 (cohomologyδ h 0 1 rfl z) =
      cohomologyδ (TauCeti.cokernelSequence_shortExact j) 0 1 rfl (cohomologyMap q 0 z) := by
  let φ : ShortComplex.mk (l ≫ j) r zero ⟶ ShortComplex.cokernelSequence j :=
    ShortComplex.homMk l (𝟙 A) q (Category.comp_id _).symm ((Category.id_comp _).trans eq.symm)
  exact cohomologyδ_naturality h (TauCeti.cokernelSequence_shortExact j) φ 0 1 rfl z
end

section
/-! Paper I, Proposition 2.6. Realizing all tangent cohomology by global velocities modulo fields. -/
variable (l : L ⟶ T) (j : T ⟶ A) [Mono j] (r : A ⟶ V)
  (zero : (l ≫ j) ≫ r = 0)
  (h : (ShortComplex.mk (l ≫ j) r zero).ShortExact)

include h in
theorem field_surjectivity
    (hi : Function.Surjective (cohomologyMap l 1))
    (ha : Subsingleton (Cohomology A 1)) {σ : Type*}
    (D : σ → ExtRow T (unitLine X))
    (mv : ∀ v : unitLine X ⟶ V, ∃ (s : σ) (f : (D s).E ⟶ A),
      (D s).i ≫ f = j ∧
      ∀ q : V ⟶ cokernel j, r ≫ q = cokernel.π j →
        f ≫ cokernel.π j = (D s).p ≫ v ≫ q) :
    Function.Surjective (fun s => boundaryOne (D s)) := by
  intro y
  obtain ⟨w,rfl⟩ := hi y
  obtain ⟨z,rfl⟩ := cohomologyδ_surjective h 0 1 rfl ha w
  obtain ⟨v,rfl⟩ := (element_bijective V).2 z
  obtain ⟨s,f,t,e⟩ := mv v
  obtain ⟨q,hq⟩ := velocity_quotient j l r zero h
  refine ⟨s,?_⟩
  rw [velocity_boundary j l r zero h q hq,map_element]
  exact moving_boundary j (D s) f (v ≫ q) t (e q hq)

omit [Mono j] in
include h in
theorem field_H2 (hi : Function.Surjective (cohomologyMap l 2))
    (ha : Subsingleton (Cohomology A 2)) (hv : Subsingleton (Cohomology V 1)) :
    Subsingleton (Cohomology T 2) := by
  have : Subsingleton (Cohomology L 2) := subsingleton_cohomology_X₁ h 1 2 rfl hv ha
  exact hi.subsingleton
end

section
/-! Paper I, Proposition 2.6. Stalk comparisons suffice for the KS boundary. -/
variable (j : T ⟶ A) (r : A ⟶ V)
  (D : ExtRow T (unitLine X)) (f : D.E ⟶ A)
  (w : unitLine X ⟶ A) (v : unitLine X ⟶ V)

/-- Only a local comparison with the translations is needed. The
vertical corrections can vary from point to point, while the projective
correction w is a single global field. -/
def chartMotions : Prop :=
  ∀ (x : X) (u : D.E.presheaf.stalk x), ∃ t : T.presheaf.stalk x,
    r.stalkₗ x (f.stalkₗ x u) + r.stalkₗ x (w.stalkₗ x (D.p.stalkₗ x u)) =
      v.stalkₗ x (D.p.stalkₗ x u) + r.stalkₗ x (j.stalkₗ x t)

theorem chart_comparison (left : D.i ≫ f = j)
    (charts : chartMotions j r D f w v) :
    ∃ m : D.E ⟶ A, D.i ≫ m = j ∧
      ∀ q : V ⟶ cokernel j, r ≫ q = cokernel.π j →
        m ≫ cokernel.π j = D.p ≫ v ≫ q := by
  refine ⟨f + D.p ≫ w,?_,?_⟩
  · rw [Preadditive.comp_add,left,← Category.assoc,D.w,zero_comp,add_zero]
  intro q hq
  rw [← hq]
  apply morphism_ext
  intro x
  ext u
  obtain ⟨t,ht⟩ := charts x u
  have hd : (j ≫ r) ≫ q = 0 := by rw [Category.assoc,hq,cokernel.condition]
  have hc := congrArg (fun k : T ⟶ cokernel j => k.stalkₗ x) hd
  simp only [Hom.stalkₗ_comp,Hom.stalkₗ_zero] at hc
  have hz : q.stalkₗ x (r.stalkₗ x (j.stalkₗ x t)) = 0 := LinearMap.congr_fun hc t
  simp only [Hom.stalkₗ_comp,Hom.stalkₗ_add,LinearMap.comp_apply,LinearMap.add_apply]
  rw [map_add,ht,map_add,hz,add_zero]
end

section
/-! Paper I, Proposition 2.6. Global KS criterion using only chart identities. -/
variable (l : L ⟶ T) (j : T ⟶ A) [Mono j] (r : A ⟶ V)
  (zero : (l ≫ j) ≫ r = 0)
  (h : (ShortComplex.mk (l ≫ j) r zero).ShortExact)

include h in
/-- To realize all classes it suffices to lift each list of
translations modulo a single global field and local vertical
corrections. The same row also yields vanishing in degree two. -/
theorem plane_motion_criterion
    (hi : Function.Surjective (cohomologyMap l 1))
    (h₂ : Function.Surjective (cohomologyMap l 2))
    (ha : ∀ d, Subsingleton (Cohomology A (d+1)))
    (hv : Subsingleton (Cohomology V 1))
    {σ : Type*} (D : σ → ExtRow T (unitLine X))
    (mv : ∀ v : unitLine X ⟶ V, ∃ (s : σ) (f : (D s).E ⟶ A) (w : unitLine X ⟶ A),
      (D s).i ≫ f = j ∧ chartMotions j r (D s) f w v) :
    Function.Surjective (fun s => boundaryOne (D s)) ∧
      Subsingleton (Cohomology T 2) := by
  refine ⟨field_surjectivity l j r zero h hi (ha 0) D ?_,
    field_H2 l j r zero h h₂ (ha 1) hv⟩
  intro v
  obtain ⟨s,f,w,t,charts⟩ := mv v
  exact ⟨s,chart_comparison j r (D s) f w v t charts⟩
end

end
end EPI.Incidence.PlaneMotion
