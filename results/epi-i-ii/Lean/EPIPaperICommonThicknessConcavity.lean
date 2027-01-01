import EPIPaperICommonThicknessLocalDivision

/-! I, §7.1. Each end contributes its neighboring order. The degree of the leading function gives discrete concavity. -/

namespace EPI.FastChain.Thickness
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory IsLocalRing
open scoped AlgebraicGeometry
open TauCeti.AlgebraicGeometry
universe u
variable {K : Type u} [Field K] {E X Y : Scheme.{u}}

section
/-! I, §7.1. The actual node equation determines the uniformizers of both components. -/
variable {y : Y} {c : X ⟶ Y} {j l : E ⟶ X} {p q : E} {t : Y.presheaf.stalk y}

/-- At one of the original (uncontracted) nodes, b cuts out the first
component and a cuts out the second. The factorization is over the same base. -/
structure Joint (j l : E ⟶ X) (p q : E) (c : X ⟶ Y) (t : Y.presheaf.stalk y) where
  x : X
  here : j p = x
  there : l q = x
  above : c x = y
  a : X.presheaf.stalk x
  b : X.presheaf.stalk x
  time : fromPoint c x above t = a * b
  first : RingHom.ker (fromPoint j p here) = Ideal.span {b}
  second : RingHom.ker (fromPoint l q there) = Ideal.span {a}
  maximal : maximalIdeal _ = Ideal.span {a,b}

theorem closed_onto [IsClosedImmersion j] {x : X} (s : j p = x) :
    Function.Surjective (fromPoint j p s) := by
  subst x
  rw [at_self]
  exact j.stalkMap_surjective p

namespace Joint
variable (e : Joint j l p q c t)

def reverse : Joint l j q p c t :=
  ⟨e.x,e.there,e.here,e.above,e.b,e.a,e.time.trans (mul_comm _ _),e.second,e.first,
    e.maximal.trans (by rw [Set.pair_comm])⟩

abbrev read (z : Y.presheaf.stalk y) := fromPoint c e.x e.above z

theorem killed : fromPoint j p e.here e.b = 0 := by
  rw [← RingHom.mem_ker,e.first,Ideal.mem_span_singleton]

theorem parameter [IsClosedImmersion j] :
    maximalIdeal (E.presheaf.stalk p) = Ideal.span {fromPoint j p e.here e.a} := by
  rw [← map_maximalIdeal_of_surjective _ (closed_onto e.here),e.maximal,Ideal.map_span,
    Set.image_insert_eq,Set.image_singleton,e.killed]
  simp

end Joint
end

section
/-! I, §7.1. The adjacent component contributes its entire order at the attachment. -/
variable {y : Y} {c : X ⟶ Y} {j l : E ⟶ X} {p q : E} {t : Y.presheaf.stalk y}
variable [AlgebraicGeometry.IsIntegral E] [IsLocallyNoetherian E]
open TauCeti.AlgebraicGeometry.Scheme

namespace Joint
variable (e : Joint j l p q c t)

theorem nonzero [IsClosedImmersion j] (hp : Order.coheight p = 1) :
    fromPoint j p e.here e.a ≠ 0 := by
  have o := ord_algebraMap_stalk_eq_one (X:=E) (x:=p) hp (specializes_refl p)
    (p:=fromPoint j p e.here e.a) (by
      rw [TopCat.Presheaf.stalkSpecializes_refl]
      exact e.parameter)
  intro h
  rw [h,map_zero,AlgebraicGeometry.Scheme.ord_zero,Pi.zero_apply] at o
  contradiction

theorem prime [IsClosedImmersion j] (hp : Order.coheight p = 1) :
    Prime e.a := by
  have t₀ : e.a ≠ 0 := fun z => e.nonzero hp (by rw [z,map_zero])
  rw [← Ideal.span_singleton_prime t₀,← e.second]
  exact RingHom.ker_isPrime _

theorem separate [IsClosedImmersion l] (hq : Order.coheight q = 1) : ¬ e.a ∣ e.b := by
  rw [← Ideal.mem_span_singleton,← e.second,RingHom.mem_ker]
  exact e.reverse.nonzero hq

variable [AlgebraicGeometry.IsIntegral X] [IsClosedImmersion j] [IsClosedImmersion l]
    {g : Y.presheaf.stalk y} {k m : ℕ}

theorem neighbor (d : Internal j c t) (hp : Order.coheight p = 1)
    (hq : Order.coheight q = 1) {u} (v : d.generic g = d.generic t ^ k * u)
    (hu : residue j u ≠ 0) (w : e.a^m ∣ e.read g) :
    (m : ℤ) - k ≤ E.ord (residue j u) p := by
  obtain ⟨s,hs⟩ := d.local_dvd e.here e.above e.first
    (show e.b ∣ e.read t by rw [read,e.time]; exact dvd_mul_left _ _) ⟨u,v⟩
  unfold read at w
  rw [hs] at w
  obtain ⟨z,rfl⟩ := crossed_power (e.prime hp) (e.separate hq) w
  have e₁ := d.leading_eq e.here e.above e.time v hs
  rw [map_mul,map_pow,map_mul,map_pow] at e₁
  exact order_bound hu hp e.parameter e₁

end Joint
end

section
/-! I, §7.1. Regularity off the two attachments and the order at the neighboring generic point. -/
variable {y : Y} {c : X ⟶ Y} {j l : E ⟶ X} {p q : E} {t : Y.presheaf.stalk y}
variable [AlgebraicGeometry.IsIntegral E] [IsLocallyNoetherian E]
open TauCeti.AlgebraicGeometry.Scheme
variable [AlgebraicGeometry.IsIntegral X] {g : Y.presheaf.stalk y} {k : ℕ}

theorem Internal.ordinary (d : Internal j c t) (p : E) (hp : Order.coheight p = 1)
    (h : RingHom.ker (j.stalkMap p).hom = Ideal.span {fromPoint c _ (d.image p) t})
    {u} (v : d.generic g = d.generic t ^ k * u) :
    0 ≤ E.ord (residue j u) p := by
  rw [← at_self] at h
  obtain ⟨s,hs⟩ := d.local_dvd rfl (d.image p) h dvd_rfl ⟨u,v⟩
  have e := d.leading_eq rfl (d.image p) (one_mul _).symm v hs
  rw [map_one,map_one,one_pow,one_mul] at e
  rw [e]
  exact ord_algebraMap_stalk_nonneg hp (specializes_refl p) _

omit [IsLocallyNoetherian E] in
theorem Joint.other_side (e : Joint j l p q c t) (d : Internal l c t)
    (v : d.Divides g k) : e.a^k ∣ e.read g :=
  d.local_dvd e.there e.above e.second (e.time ▸ dvd_mul_right _ _) v
end

section
/-! I, §7.1. Leading terms on a two-pointed component have nonpositive total order at the attachments. -/
variable {y : Y} {c : X ⟶ Y} {j l : E ⟶ X} {p q : E} {t : Y.presheaf.stalk y}
variable [AlgebraicGeometry.IsIntegral E] [E.Over (Spec (.of K))]

structure EndPoint (K : Type u) [Field K] {E : Scheme.{u}} [E.Over (Spec (.of K))]
    (p : E) : Prop where
  closed : Order.coheight p = 1
  degree : (E ↘ Spec (.of K)).residueDegree p = 1

/-- Only the two attachment points allow denominators in the leading term. -/
structure Component (K : Type u) [Field K] [E.Over (Spec (.of K))]
    (j : E ⟶ X) (p q : E) (c : X ⟶ Y) (t : Y.presheaf.stalk y)
    : Prop extends Internal j c t where
  left : EndPoint K p
  right : EndPoint K q
  distinct : p ≠ q
  away : ∀ z, z ≠ p → z ≠ q →
    RingHom.ker (j.stalkMap z).hom = Ideal.span {fromPoint c _ (image z) t}

variable [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsNoetherian E]
    [IsProper (E ↘ Spec (.of K))] [SmoothOfRelativeDimension 1 (E ↘ Spec (.of K))]

theorem Component.balance (d : Component K j p q c t)
    {g : Y.presheaf.stalk y} {k : ℕ} {u}
    (v : d.generic g = d.generic t ^ k * u) (hu : residue j u ≠ 0) :
    E.ord (residue j u) p + E.ord (residue j u) q ≤ 0 := by
  apply two_orders K d.left.closed d.right.closed d.distinct d.left.degree d.right.degree hu
  intro z hz a b
  exact d.ordinary _ hz (d.away z a b) v
end

section
/-! I, §7.1. For each interior component twice the vertical order dominates the sum of its neighbors. -/
variable {y : Y} {c : X ⟶ Y} {j l : E ⟶ X} {p q : E} {t : Y.presheaf.stalk y}
variable [AlgebraicGeometry.IsIntegral E] [E.Over (Spec (.of K))]
variable [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsNoetherian E]
    [IsProper (E ↘ Spec (.of K))] [SmoothOfRelativeDimension 1 (E ↘ Spec (.of K))]
    {r : E ⟶ X} [IsClosedImmersion j] [IsClosedImmersion l] [IsClosedImmersion r]
    {P Q : E} {g : Y.presheaf.stalk y} {k m n : ℕ}

theorem Component.concavity (d : Component K j p q c t)
    (a : Joint j l p P c t) (b : Joint j r q Q c t)
    (hP : Order.coheight P = 1) (hQ : Order.coheight Q = 1)
    (v : d.Divides g k) (w : ¬ d.Divides g (k+1))
    (u : a.a^m ∣ a.read g) (z : b.a^n ∣ b.read g) : m + n ≤ 2*k := by
  obtain ⟨s,e,h⟩ := d.leading v w
  have L := a.neighbor d.toInternal d.left.closed hP e h u
  have R := b.neighbor d.toInternal d.right.closed hQ e h z
  have t₀ := d.balance e h
  omega
end

end
end EPI.FastChain.Thickness
