import EPIPaperICommonPlumbingCoherentCharts
import EPIPaperICommonDescentGraphComponent

/-! I, §7.2. The same horizontal ideal after power base change has the multiplied exponent and the expected multiplication formula. -/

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
/-! I, §7.2. Pull back the completed ideal of the original section under the chosen power map. -/
open Thickness (fromPoint at_self at_local)
variable {x : Z} {k : Z ⟶ R} {π' : R ⟶ Spec (.of (PowerSeries K))}
    {w : R ⟶ Y} {e : ℕ}

theorem stalk_over (J : Y.IdealSheafData) {y : Y} {z : R} (h : w z = y) :
    (J.comap w).stalkIdeal z = (J.stalkIdeal y).map (fromPoint w z h) := by
  subst y
  rw [at_self,stalkIdeal_comap]

theorem completed_over (J : Y.IdealSheafData) (p : k ≫ w = i) (x : Z) :
    completedIdeal (J.comap w) (k x) = (completedIdeal J (i x)).map (transport p x) := by
  have h : w (k x) = i x := congrArg (fun a : Z ⟶ Y => a x) p
  rw [completedIdeal,completedIdeal,stalk_over J h,Ideal.map_map,Ideal.map_map]
  congr 1
end

section
/-! I, §7.2. Both generators of the coarse completed ideal from the actual section. -/
open Thickness (fromPoint at_self at_local)
variable {x : Z} {k : Z ⟶ R} {π' : R ⟶ Spec (.of (PowerSeries K))}
    {w : R ⟶ Y} {e : ℕ}
variable [IsClosedImmersion i] [IsLocallyNoetherian Y] [IsSeparated π]
    {f g : Spec (.of (PowerSeries K)) ⟶ Z} {t : Completion.PairedAt x f g}
    {m j : ℕ} {ξ : K} {d : Lift i π t}
    {s : Uniformization (localBase π (i x)) (specializeAt i t) d.u d.v m}
    {h : IsPrimitiveRoot ξ m}

theorem Located.equations (L : Located s h j)
    (c : Cut (localBase π (i x)) (specializeAt i t)) :
    completedIdeal L.σ.ker (i x) = Ideal.span
      {d.u - localBase π (i x) s.q.toPowerSeries^j,
        localBase π (i x) s.q.toPowerSeries^(m-j) - d.v} := by
  have a := L.σ.isClosedImmersion_of_comp_eq_id L.base
  have z := pull_kernel L.hits
  have v : Completion.pull L.σ L.hits =
      L.w.ρ.comp (algebraMap _ (formalRing (Y.presheaf.stalk (i x)))) := RingHom.ext L.eval
  have u : Function.Surjective (Completion.pull L.σ L.hits) := by
    intro z
    exact ⟨atBase π _ z,time_on_section L.base L.hits _⟩
  rw [v] at u z
  rw [completedIdeal,← z,← completed_kernel L.w.ρ u]
  exact graph_kernel s c L.w.base L.w.u L.w.v
end

section
/-! I, §7.2. A graph at position j becomes the graph with exponent je after the chosen power change. -/
open Thickness (fromPoint at_self at_local)
variable {x : Z} {k : Z ⟶ R} {π' : R ⟶ Spec (.of (PowerSeries K))}
    {w : R ⟶ Y} {e : ℕ}
variable [IsClosedImmersion i] [IsLocallyNoetherian Y] [IsSeparated π]
    {f g : Spec (.of (PowerSeries K)) ⟶ Z} {t : Completion.PairedAt x f g}
    {m j : ℕ} {ξ : K} {d : Lift i π t}
    {s : Uniformization (localBase π (i x)) (specializeAt i t) d.u d.v m}
    {h : IsPrimitiveRoot ξ m}
variable [IsClosedImmersion k] {he : e ≠ 0} {p : k ≫ w = i}
  (V : Uniformization (localBase π' (k x)) (specializeAt k t)
    (transport p x d.u) (transport p x d.v) (m*e))

theorem Located.equations_after (L : Located s h j)
    (c : Cut (localBase π (i x)) (specializeAt i t))
    (a : w ≫ π = π' ≫ powerBase K he)
    (v : PowerSeries.expand e he s.q.toPowerSeries = V.q.toPowerSeries^e) :
    completedIdeal (L.σ.ker.comap w) (k x) = Ideal.span
      {transport p x d.u - localBase π' (k x) V.q.toPowerSeries^(j*e),
        localBase π' (k x) V.q.toPowerSeries^(m*e-j*e) - transport p x d.v} := by
  rw [completed_over _ p,L.equations c,Ideal.map_span,Set.image_insert_eq,Set.image_singleton]
  simp only [map_sub,map_pow,transport_base p he a,v,← pow_mul]
  rw [Nat.mul_comm e j,Nat.mul_comm e (m-j),Nat.sub_mul]
end

section
/-! I, §7.2. The actual pulled-back horizontal ideal has the prescribed multiplied character, with its multiplication map. -/
open Thickness (fromPoint at_self at_local)
variable {x : Z} {k : Z ⟶ R} {π' : R ⟶ Spec (.of (PowerSeries K))}
    {w : R ⟶ Y} {e : ℕ}
variable [IsClosedImmersion i] [IsLocallyNoetherian Y] [IsSeparated π]
    {f g : Spec (.of (PowerSeries K)) ⟶ Z} {t : Completion.PairedAt x f g}
    {m j : ℕ} {ξ : K} {d : Lift i π t}
    {s : Uniformization (localBase π (i x)) (specializeAt i t) d.u d.v m}
    {h : IsPrimitiveRoot ξ m}
variable [IsClosedImmersion k] {he : e ≠ 0} {p : k ≫ w = i}
  (V : Uniformization (localBase π' (k x)) (specializeAt k t)
    (transport p x d.u) (transport p x d.v) (m*e))
variable {η : K} (H : IsPrimitiveRoot η (m*e))

theorem Located.weight_after (L : Located s h j)
    (c : Cut (localBase π (i x)) (specializeAt i t))
    (c' : Cut (localBase π' (k x)) (specializeAt k t))
    (a : w ≫ π = π' ≫ powerBase K he)
    (v : PowerSeries.expand e he s.q.toPowerSeries = V.q.toPowerSeries^e)
    (u : 0 < j) (b : j < m) :
    Nonempty (AtNode V H (j*e) (L.σ.ker.comap w)) := by
  have r := Nat.mul_pos u (Nat.pos_of_ne_zero he)
  have n := Nat.mul_lt_mul_of_pos_right b (Nat.pos_of_ne_zero he)
  have l := Nat.add_sub_of_le n.le
  have k := (graph_span V H c' l).trans (L.equations_after V c a v).symm
  let D := LinearEquiv.ofInjective _ (graph_injective V H l r (Nat.sub_pos_of_lt n))
  refine ⟨⟨D.trans (LinearEquiv.ofEq _ _ k),fun t => ?_⟩⟩
  change V.φ (pair V H l (graph V H l) t) = _
  rw [pair_apply,graph_eq,equationAt,ite_eq_right r.ne']
end

end
end EPI.FastChain.Descent
