import EPIPaperICommonCoarseOverlapReadout

/-! I, §7.5. Simultaneous changes at two nodes supply the literal four ends of the first rank bound. -/

namespace EPI.FastChain.Coarse
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MonoidalCategory MonoidalClosed Opposite
open Scheme.Modules TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry
universe u
variable {X Y : Scheme.{u}} {M N P : X.Modules} {U V : X.Opens} {x : X}

section
/-! I, §7.5. The change of basis needed on one of the principal overlaps. -/
open Pole FirstRank
open EPI.Incidence.Coble.TwoWeights.BinaryFrame (shrink baseMap)
variable {K : Type u} [Field K] {d : ℕ} {O N W : X.Opens} {x : X}
  {c : CompletedNode K M x d} {h : x ∈ N} {b : Fin 2}
  {j : W ⟶ O} {k : W ⟶ N} {F : LineCover.Frame M O (Fin (d+1))}
  {l : ℕ → ℤ}
open EPI.Incidence.Coble.TwistedNode
attribute [local instance] weightModule
variable {T : NodeFrame K (Fin (d+1))}

/-- What is actually required of one change of frame. Integrality
is checked on the whole node module, whereas the Laurent identity
only involves cleared sections of the chosen ordinary frame. -/
structure Aligns (c : CompletedNode K M x d) (T : NodeFrame K (Fin (d+1)))
    (h : x ∈ N) (b : Fin 2) (j : W ⟶ O) (k : W ⟶ N)
    (F : LineCover.Frame M O (Fin (d+1))) (l : ℕ → ℤ) where
  δ : Equiv.Perm (Fin (d+1))
  A : (Fin (d+1) → LaurentSeries K) →ₗ[LaurentSeries K] (Fin (d+1) → LaurentSeries K)
  inj : Function.Injective A
  integral : ∀ u : c.s.LocalSections, ∀ i, AxisValue T.h T.hm (T.R i) b (A (axes c.s b u) i)
  value : ∀ (r : Fin (d+1)) (a : Γ(X,N)) (z : Γ(M,N)),
    shrink M k z = baseMap k a • shrink M j (F r) → ∀ i,
    A (fun t => seriesIn K (c.atEnd h b t z)) (δ i) =
      seriesIn K (c.branch h b a) * (if r = i then seriesIn K PowerSeries.X ^ l i.val else 0)

theorem same_coarse {c' : CompletedNode K M x d} (e : c'.e = c.e) (h : x ∈ N) (b : Fin 2) :
    c'.coarse h b = c.coarse h b := by
  unfold CompletedNode.coarse CompletedNode.germs
  rw [e]

theorem same_branch {c' : CompletedNode K M x d} (e : c'.e = c.e) (p : c'.s.m = c.s.m)
    (h : x ∈ N) (b : Fin 2) : c'.branch h b = c.branch h b := by
  have f : ∀ z : Γ(X,N), c'.coarse h b z = c.coarse h b z := DFunLike.congr_fun (same_coarse e h b)
  apply RingHom.ext
  intro z
  rw [CompletedNode.branch_eq,CompletedNode.branch_eq]
  change PowerSeries.expand c'.s.m c'.s.hm (c'.coarse h b z) = PowerSeries.expand c.s.m c.s.hm (c.coarse h b z)
  rw [f]
  congr
end

section
/-! I, §7.5. Glue the two branch changes and read coefficients in the new actual completed node. -/
open Pole FirstRank
open EPI.Incidence.Coble.TwoWeights.BinaryFrame (shrink baseMap)
variable {K : Type u} [Field K] {d : ℕ} {O N W : X.Opens} {x : X}
  {c : CompletedNode K M x d} {h : x ∈ N} {b : Fin 2}
  {j : W ⟶ O} {k : W ⟶ N} {F : LineCover.Frame M O (Fin (d+1))}
  {l : ℕ → ℤ}
open EPI.Incidence.Coble.TwistedNode
attribute [local instance] weightModule
variable {T : NodeFrame K (Fin (d+1))}

def Aligns.Applied (g : Aligns c T h b j k F l) (c' : CompletedNode K M x d) : Prop :=
  c'.e = c.e ∧ c'.s = T ∧ ∀ (z : Γ(M,N)) (i : Fin (d+1)), seriesIn K (c'.atEnd h b i z) =
    g.A (fun t => seriesIn K (c.atEnd h b t z)) i

theorem Aligns.both (a : c.s.m = T.m) (n : ∀ i, T.R i ≠ 0)
    {V : X.Opens} {u : V ⟶ O} {v : V ⟶ N} {l' : ℕ → ℤ}
    (g : Aligns c T h 0 j k F l) (q : Aligns c T h 1 u v F l') :
    ∃ c' : CompletedNode K M x d, g.Applied c' ∧ q.Applied c' := by
  let A := ![g.A,q.A]
  obtain ⟨c',e,s,w⟩ := change_completed c a n A
    (by intro b; fin_cases b; exact g.inj; exact q.inj)
    (by intro b; fin_cases b; exact g.integral; exact q.integral)
  exact ⟨c',⟨e,s,w h 0⟩,⟨e,s,w h 1⟩⟩

theorem Aligns.Applied.coefficients [M.IsQuasicoherent]
    {g : Aligns c T h b j k F l} {c' : CompletedNode K M x d}
    (r : g.Applied c') (p : c.s.m = T.m)
    (n : IsAffineOpen N) (a : Γ(X,N)) (e : W = X.basicOpen a) (y : c.branch h b a ≠ 0) :
    Coefficients c' h b j k F l := by
  have q := same_branch r.1 (show c'.s.m = c.s.m by rw [r.2.1,p]) h b
  refine from_laurent n a e (q.symm ▸ y) g.δ ?_
  intro i w z d t
  rw [r.2.2,q,g.value i w z d]
end

section
/-! I, §7.5. The same pair of actual node maps now supplies the finite and infinite sides of the rank test. -/
open Pole FirstRank
open EPI.Incidence.Coble.TwoWeights.BinaryFrame (shrink baseMap)
variable {K : Type u} [Field K] {d : ℕ} {N : X.Opens} {x : X}
  {c : CompletedNode K M x d} {h : x ∈ N} {b : Fin 2}
  {l : ℕ → ℤ}
open EPI.Incidence.Coble.TwistedNode
attribute [local instance] weightModule
variable {T : NodeFrame K (Fin (d+1))}
open EPI.Incidence.Coble.AlgebraicGerm.FastModel
variable {S : Scheme.{u}} {ρ : S ⟶ Spec (.of K)} {o : Spec (.of K) ⟶ S}
    {z : X ⟶ Spec (.of K)} {D : FourPoint ρ o z} {A : Coordinate.Chart D}
    {F : LineCover.Frame M D.O (Fin (d+1))} {c' : CompletedNode K M x d} [M.IsQuasicoherent]

theorem Aligns.Applied.finite {a : K}
    {r : Coordinate.ChartOverlap A (c.coarse h b) (Coordinate.taylorMap a)}
    {g : Aligns c T h b r.j r.k F l} (q : g.Applied c') (p : c.s.m = T.m) :
    ∃ s : Side F A.α c' b l, s.finite a := by
  have e := same_coarse q.1 h b
  refine ⟨⟨N,r.n,h,r.t,?_,r.W,r.j,r.k,r.eq,?_,
    q.coefficients p r.n r.t r.eq r.nonzero_on_cover⟩,?_⟩
  · rw [same_branch q.1 (show c'.s.m = c.s.m by rw [q.2.1,p])]
    exact r.nonzero_on_cover
  · intro t
    rw [e,← point_constant a t]
    exact r.finite _
  change Bare r.k (c'.coarse h b) (coordinate (toMark r.j A.α) Polynomial.X) (atPoint a Polynomial.X)
  rw [e]
  exact r.finite _

theorem Aligns.Applied.infinite
    {r : Coordinate.ChartOverlap A (c.coarse h b) (reverseMap K one_ne_zero)}
    {g : Aligns c T h b r.j r.k F l} (q : g.Applied c') (p : c.s.m = T.m) :
    ∃ s : Side F A.α c' b l, s.infinite := by
  have e := same_coarse q.1 h b
  refine ⟨⟨N,r.n,h,r.t,?_,r.W,r.j,r.k,r.eq,?_,
    q.coefficients p r.n r.t r.eq r.nonzero_on_cover⟩,?_⟩
  · rw [same_branch q.1 (show c'.s.m = c.s.m by rw [q.2.1,p])]
    exact r.nonzero_on_cover
  · rw [e]
    exact r.constants
  obtain ⟨x,u,v⟩ := r.infinite
  refine ⟨x,u,?_⟩
  change Bare r.k (c'.coarse h b) x PowerSeries.X
  rw [e]
  exact v
end

section
/-! I, §7.5. Two changes of completed node and four actual comparisons give the exact first-rank hypotheses. -/
open Pole FirstRank
open EPI.Incidence.Coble.TwoWeights.BinaryFrame (shrink baseMap)
variable {K : Type u} [Field K] {d : ℕ} {N : X.Opens} {x : X}
  {c : CompletedNode K M x d} {h : x ∈ N} {b : Fin 2}
  {l : ℕ → ℤ}
open EPI.Incidence.Coble.TwistedNode
attribute [local instance] weightModule
variable {T : NodeFrame K (Fin (d+1))}
open EPI.Incidence.Coble.AlgebraicGerm.FastModel
variable {S : Scheme.{u}} {ρ : S ⟶ Spec (.of K)} {o : Spec (.of K) ⟶ S}
    {z : X ⟶ Spec (.of K)} {D : FourPoint ρ o z} {A : Coordinate.Chart D}
    {F : LineCover.Frame M D.O (Fin (d+1))} {c' : CompletedNode K M x d} [M.IsQuasicoherent]
open Coordinate (ChartOverlap taylorMap)
open Coordinate.Reciprocal (longPoint shortPoint)
variable [IsSeparated z]

theorem aligned_ends {H : Branches} {E : ℤ} {R : NodeFrame K (Fin (d+1))}
    {c : CompletedNode K M (longPoint D) d} {q : CompletedNode K M (shortPoint D) d}
    {u : longPoint D ∈ N} {v : shortPoint D ∈ N}
    {r₀ : ChartOverlap A (c.coarse u 0) (taylorMap (A.z 0))}
    {r₁ : ChartOverlap A (c.coarse u 1) (taylorMap (A.z 1))}
    {r₂ : ChartOverlap A (q.coarse v 0) (taylorMap (A.z 2))}
    {r₃ : ChartOverlap A (q.coarse v 1) (reverseMap K one_ne_zero)}
    (p : c.s.m = T.m) (s : q.s.m = R.m) (w : ∀ j, T.R j ≠ 0) (y : ∀ j, R.R j ≠ 0)
    (i : T.m = H.index 0 ∧ T.m = H.index 1 ∧ R.m = H.index 2)
    (e₀ : Aligns c T u 0 r₀.j r₀.k F (H.left 0))
    (e₁ : Aligns c T u 1 r₁.j r₁.k F (H.left 1))
    (e₂ : Aligns q R v 0 r₂.j r₂.k F (H.left 2))
    (e₃ : Aligns q R v 1 r₃.j r₃.k F (fun j => H.index 2 * E + H.last j)) :
    Nonempty (FourEnds F A.α H E) := by
  obtain ⟨b,g₀,g₁⟩ := Aligns.both p w e₀ e₁
  obtain ⟨t,g₂,g₃⟩ := Aligns.both s y e₂ e₃
  exact ⟨⟨A.aff,longPoint D,shortPoint D,
    point_closed (b:=z) (p:=D.q 0 ≫ D.ν) (by rw [Category.assoc,D.base,D.rational]),
    point_closed (b:=z) (p:=D.q 2 ≫ D.ν) (by rw [Category.assoc,D.base,D.rational]),
    fun a l r => (D.mem a).mpr ⟨l,r⟩,b,t,by rw [g₀.2.1,g₂.2.1];exact i,
    g₀.finite (r:=r₀) p,g₁.finite (r:=r₁) p,g₂.finite (r:=r₂) s,g₃.infinite (r:=r₃) s⟩⟩
end

end
end EPI.FastChain.Coarse
