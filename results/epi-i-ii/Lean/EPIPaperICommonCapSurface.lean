import EPIPaperICommonCapMaximum

/-! Use one smoothing and both actual plane systems for all degrees in the strip -/

namespace EPI.Incidence.Coble.TwoWeights.Applications
noncomputable section
set_option autoImplicit false
open EPI.Mixed EPI.Elliptic SmoothingWithArcs Cusp FastCurve
open EPI.Moment EPI.Moment.Rotation
open EPI.Tail (U root_bounds floorSum)
open EPI.Tail.Middle (admissible)
open Filter Topology Module Finset
universe u
variable {D : Div} {P : Powers} {z : ℚ} {K : Type u} [Field K]
variable {v : Ten → K × K} {m : ℝ}
open EPI.Moment.Rotation.Wide

open EPI.Mixed.Effective
open EPI.Incidence.Marked
variable {j : Row} {g : Strip} {i : ℤ}
open EPI.Directional BiranII EPIShared.ActualAtSitesMatrix
open EPI.Incidence.Coble.Normal EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.Bridge
open EPI.Incidence.Coble.LocalDisk EPI.Incidence.Coble.MarkedSlice
open EPI.Incidence.Image EPIOneMarkedRees
open EPI.Incidence.Coble.CurveField EPI.Incidence.Coble.IntegralSpecialization


section
/-! The linked bound on the common smoothed configuration, with no residual hypotheses -/
variable [CharZero K] [IsAlgClosed K] {e : FieldOfDefinition →+* K}
    {w : Ten → Geometric K × Geometric K} {F B : Bin (Geometric K)}
    {b : Fin 2 → Geometric K} {Zg : FastContacts.Family e w F}
    {x : Site} {f : ℝ}

theorem model_null_one (u : LocalModel e w F B b Zg) : NullOne w :=
  null_one u.rigid.1.marks u.rigid.1.strict_bound

theorem model_target (u : LocalModel e w F B b Zg)
    (t : Trial j D P z x f) (g : Extra j x f)
    (a : Effective.Cone j (Effective.Ten.mean D.2) (Effective.Ten.norm D.2)) :
    Target w (Mixed.residual D P) (fastNeed D P z) (slowNeed D P z)
      (pair (Mixed.residual D P) Cusp.slow) ≤ max 0 (euler D) :=
  t.direct g a (on_surface u) (model_null_one u)

theorem model_sharp (u : LocalModel e w F B b Zg)
    (t : Trial j D P z x f) (g : Extra j x f)
    (a : Effective.Cone j (Effective.Ten.mean D.2) (Effective.Ten.norm D.2))
    {m : TenOrders} {d : ℕ} {σ : Equiv.Perm Ten} (r : planeData (m ∘ σ) d = D)
    (y : Ranks u.fast_smooth.actual u.smooth.actual D P z) :
    upperAt m d ∧ PrimeTest m (d+1) := by
  have h := model_target u t g a
  obtain ⟨_,_,_,_,ad,_⟩ := (on_smoothing u).2.2.2.2.2 (Fin.castLEEmb (by decide : 4 ≤ 10))
  have l : 0 < P.a.toNat := by have := t.contact.left; omega
  have k : 0 < P.b.toNat := by have := t.contact.right; omega
  obtain ⟨q,s,o⟩ := CentralJets.slow_first u.fast_smooth.actual u.smooth.actual D
    ad u.fast_prime u.separate.1 z.den_pos t.contact.numerator.1 l k
    rfl t.degrees.1 t.degrees.2 y.elliptic y.genus_two
  exact central_sharp (central_on u)
    (plane_attains _ _ r z.den_pos t.contact.numerator.1 l k s q (o.trans h))
end

section
/-! Translate the two Euclidean caps to the ordinary natural orders of the articles -/
def signed (q : TenOrders) : Ten → ℤ := fun i => q i

def angle (q : TenOrders) := radius (unitOrder (realOrders q) - equalUnit)

def average (q : TenOrders) := (∑ i, (q i:ℝ))/10

theorem actual_scale (q : TenOrders) :
    Effective.Ten.norm (signed q) = radius (realOrders q) ∧
    Effective.Ten.mean (signed q) = average q ∧ Effective.Ten.theta (signed q) = angle q := by
  simp only [Effective.Ten.norm,Effective.Ten.mean,Effective.Ten.total,
    Effective.Ten.theta,angle,average,signed,Int.cast_sum,Int.cast_natCast,
    radius,unitOrder,realOrders,equalUnit,Pi.sub_apply,EPI.Tail.r,and_self]

def InCap (j : Row) (q : TenOrders) :=
  (∀ i, 0 < q i) ∧ angle q ≤ j.rho ∧
    (j=.large → 500000 ≤ average q ∨ 1581139 ≤ radius (realOrders q))

theorem InCap.cone {q : TenOrders} (h : InCap j q) :
    Effective.Cone j (Effective.Ten.mean (signed q)) (Effective.Ten.norm (signed q)) := by
  have p (i : Ten) : 0 < signed q i := by unfold signed; exact_mod_cast h.1 i
  have g : Effective.Ten.theta (signed q) ≤ j.rho := by rw [(actual_scale q).2.2]; exact h.2.1
  refine Effective.Ten.cone p g ?_
  intro r
  subst j
  rcases h.2.2 rfl with m|m
  · rwa [(actual_scale q).2.1]
  rw [← (actual_scale q).1] at m
  exact (Effective.Ten.large p g m).threshold rfl

theorem InCap.labels {q : TenOrders} (h : InCap j q) (n : ∃ i k, q i ≠ q k) :
    ∃ σ : Equiv.Perm Ten, CapOrder (signed q ∘ σ) ∧
      Effective.Cone j (Effective.Ten.mean (signed q ∘ σ)) (Effective.Ten.norm (signed q ∘ σ)) ∧
      ∀ d : ℕ, radius (realOrders q) ≤ d → (d:ℝ) ≤ radius (realOrders q)+EPI.Tail.r-3 →
        Band j (capStrip (planeData (q ∘ σ) d)) := by
  have y : ∃ i k, signed q i ≠ signed q k := by simpa [signed] using n
  have p (i : Ten) : 0 < signed q i := by unfold signed; exact_mod_cast h.1 i
  have g : Effective.Ten.theta (signed q) ≤ j.rho := by rw [(actual_scale q).2.2]; exact h.2.1
  obtain ⟨σ,t,b⟩ := cap_arrange p g h.cone.threshold y
  obtain ⟨a,r⟩ := Effective.Ten.perm (signed q) σ
  refine ⟨σ,t,by rw [a,r]; exact h.cone,fun d l u => b d ?_ ?_⟩ <;>
    rwa [(actual_scale q).1,Int.cast_natCast]
end

section
/-! Keep the same smoothing, marking and integral powers in the residual and rank statements -/
variable [CharZero K] [IsAlgClosed K] {e : FieldOfDefinition →+* K}
    {w : Ten → Geometric K × Geometric K} {F B : Bin (Geometric K)}
    {b : Fin 2 → Geometric K} {Zg : FastContacts.Family e w F}
    {x : Site} {f : ℝ}

def CapPrepared (u : LocalModel e w F B b Zg) (j : Row) (q : TenOrders) : Prop :=
  ∃ σ : Equiv.Perm Ten, CapOrder (signed q ∘ σ) ∧
    ∀ d : ℕ, radius (realOrders q) ≤ d → (d:ℝ) ≤ radius (realOrders q)+EPI.Tail.r-3 →
      let D := planeData (q ∘ σ) d
      ∃ (P : Powers) (x : Site) (f : ℝ), ∀ N : ℕ, ∃ z : ℚ,
        N < z.den ∧ Trial j D P z x f ∧ Extra j x f ∧ Joint.{u} D P z ∧
        Target w (Mixed.residual D P) (fastNeed D P z) (slowNeed D P z)
          (pair (Mixed.residual D P) Cusp.slow) ≤ max 0 (euler D) ∧
        (Ranks u.fast_smooth.actual u.smooth.actual D P z →
          genericDim q (d+1) = tri (d+1) - jetLength q ∧ PrimeTest q (d+1))

theorem prepare_cap (u : LocalModel e w F B b Zg) {q : TenOrders}
    (h : InCap j q) (n : ∃ i k, q i ≠ q k) : CapPrepared u j q := by
  obtain ⟨σ,h₁,c,a⟩ := h.labels n
  refine ⟨σ,h₁,fun d l v => ?_⟩
  let D := planeData (q ∘ σ) d
  let g := capStrip D
  obtain ⟨i,m,r⟩ := Strip.protect (a d l v) (represents D)
  refine ⟨Strip.powers (EPI.Mixed.numbers D) i,g.site i,g.f i,fun N => ?_⟩
  obtain ⟨z,t,j⟩ := r N
  have p := trial j
  refine ⟨z,t,p,m,p.joint h₁,model_target u p m c,fun y => ?_⟩
  have k := model_sharp u p m c (m:=q) (d:=d) (σ:=σ) rfl y
  exact ⟨le_antisymm k.1 (expected_le _ _),k.2⟩
end

section
/-! Explicit closed radii on the same marked smoothing, before invoking the two geometric ranks -/
variable [CharZero K] [IsAlgClosed K] {e : FieldOfDefinition →+* K}
    {w : Ten → Geometric K × Geometric K} {F B : Bin (Geometric K)}
    {b : Fin 2 → Geometric K} {Zg : FastContacts.Family e w F}
    {x : Site} {f : ℝ}

theorem all_orders (u : LocalModel e w F B b Zg) {q : TenOrders}
    (p : ∀ i, 0 < q i) (n : ∃ i k, q i ≠ q k) (c : angle q ≤ 0.000003) :
    CapPrepared u .all q :=
  prepare_cap u ⟨p,c,by simp⟩ n

theorem large_orders (u : LocalModel e w F B b Zg) {q : TenOrders}
    (p : ∀ i, 0 < q i) (n : ∃ i k, q i ≠ q k) (c : angle q ≤ 0.000425)
    (k : 500000 ≤ average q ∨ 1581139 ≤ radius (realOrders q)) :
    CapPrepared u .large q :=
  prepare_cap u ⟨p,c,fun _ => k⟩ n

theorem common_surface (e : FieldOfDefinition →+* K) :
    ∃ w F B b Zg, ∃ u : LocalModel e w F B b Zg,
      ∀ (j : Row) (q : TenOrders), InCap j q → (∃ i k, q i ≠ q k) → CapPrepared u j q := by
  obtain ⟨w,F,B,b,Zg,u⟩ := geometric_model e
  exact ⟨w,F,B,b,Zg,u,fun _ _ h n => prepare_cap u h n⟩
end

end
end EPI.Incidence.Coble.TwoWeights.Applications
