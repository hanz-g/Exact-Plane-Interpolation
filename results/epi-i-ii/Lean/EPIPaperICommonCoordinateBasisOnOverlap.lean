import EPIPaperICommonCoordinateOverlapParameters

/-! I, §7.1. Read both coarse charts on the same principal opens and clear a power for each vector. -/

namespace EPI.FastChain.Coordinate
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.projectiveLine
open IsLocalRing Polynomial
universe u
variable {K : Type u} [Field K] {R Z : Scheme.{u}}
    {ρ : R ⟶ Spec (.of K)} {p : Spec (.of K) ⟶ R}

section
/-! I, §7.1. Reading the coefficient matrices on each side gives the exact end tests. -/
open EPI.Incidence.Coble.AlgebraicGerm.FastModel
variable {b : Z ⟶ Spec (.of K)} {D : FourPoint ρ p b}
open Pole FirstRank
open EPI.Incidence.Coble.TwoWeights.BinaryFrame (baseMap)
variable {N : Z.Opens} {β : Γ(Z,N) →+* PowerSeries K} {A : Chart D}
    {φ : K[X] →+* LaurentSeries K}
open EPI.Incidence.Coble.TwistedNode
variable {m : ℕ} {M : Z.Modules} {x : Z} {b' : Fin 2}
    {c : CompletedNode K M x m} {hx : x ∈ N} {l : ℕ → ℤ} {F : LineCover.Frame M D.O (Fin (m+1))}
namespace ChartOverlap

theorem nonzero_on_cover (d : ChartOverlap A (c.coarse hx b') φ) :
    c.branch hx b' d.t ≠ 0 := by
  rw [CompletedNode.branch_eq]
  exact fun e => d.nonzero (expand_injective c.s.hm (e.trans (map_zero _).symm))

theorem to_finite {a : K} (d : ChartOverlap A (c.coarse hx b') (taylorMap a))
    (h : Coefficients c hx b' d.j d.k F l) :
    ∃ s : Side F A.α c b' l, s.finite a := by
  refine ⟨⟨N,d.n,hx,d.t,d.nonzero_on_cover,d.W,d.j,d.k,d.eq,?_,h⟩,d.finite X⟩
  intro t
  rw [← point_constant a t]
  exact d.finite _

theorem to_infinite (d : ChartOverlap A (c.coarse hx b') (reverseMap K one_ne_zero))
    (h : Coefficients c hx b' d.j d.k F l) :
    ∃ s : Side F A.α c b' l, s.infinite :=
  ⟨⟨N,d.n,hx,d.t,d.nonzero_on_cover,d.W,d.j,d.k,d.eq,d.constants,h⟩,d.infinite⟩

end ChartOverlap
end

section
/-! I, §7.1. Clear a power of the principal equation for each basis vector. -/
open EPI.Incidence.Coble.AlgebraicGerm.FastModel
variable {b : Z ⟶ Spec (.of K)} {D : FourPoint ρ p b}
open Pole FirstRank
open EPI.Incidence.Coble.TwoWeights.BinaryFrame (baseMap)
variable {N : Z.Opens} {β : Γ(Z,N) →+* PowerSeries K} {A : Chart D}
    {φ : K[X] →+* LaurentSeries K}
open EPI.Incidence.Coble.TwistedNode
variable {m : ℕ} {M : Z.Modules} {x : Z} {b' : Fin 2}
    {c : CompletedNode K M x m} {hx : x ∈ N} {l : ℕ → ℤ} {F : LineCover.Frame M D.O (Fin (m+1))}
open EPI.Incidence.Coble.TwoWeights.BinaryFrame (shrink)
variable {W : Z.Opens}

theorem clear_vector [M.IsQuasicoherent] (n : IsAffineOpen N) (a : Γ(Z,N))
    (k : W ⟶ N) (e : W = Z.basicOpen a) (v : Γ(M,W)) :
    ∃ i : ℕ, ∃ t : Γ(M,N), shrink M k t = baseMap k (a^i) • v := by
  subst W
  have := M.isLocalizedModule_basicOpenRestrict n a
  obtain ⟨i,t,h⟩ := IsLocalizedModule.Away.surj (M.basicOpenRestrict a) a v
  exact ⟨i,t,h.symm⟩

/-- Record only the change of frame on the punctured neighbourhood of a node. -/
def Matches (c : CompletedNode K M x m) (hx : x ∈ N) (b' : Fin 2)
    (F : LineCover.Frame M D.O (Fin (m+1))) (l : ℕ → ℤ) : Prop :=
  ∃ δ : Equiv.Perm (Fin (m+1)), ∀ {W : Z.Opens} (j : W ⟶ D.O) (k : W ⟶ N),
    IsAffineOpen W → Nonempty W →
    ∀ (r : Fin (m+1)) (a : Γ(Z,N)) (t : Γ(M,N)),
      shrink M k t = baseMap k a • shrink M j (F r) →
      ∀ i : Fin (m+1), PowerSeries.X ^ (-(l i.val)).toNat * c.atEnd hx b' (δ i) t =
        PowerSeries.X ^ (l i.val).toNat * (if r = i then c.branch hx b' a else 0)
end

section
/-! I, §7.1. The coarse ring map is fixed by the two arcs; the overlap only needs a change of frame. -/
open EPI.Incidence.Coble.AlgebraicGerm.FastModel
variable {b : Z ⟶ Spec (.of K)} {D : FourPoint ρ p b}
open Pole FirstRank
open EPI.Incidence.Coble.TwoWeights.BinaryFrame (baseMap)
variable {N : Z.Opens} {β : Γ(Z,N) →+* PowerSeries K} {A : Chart D}
    {φ : K[X] →+* LaurentSeries K}
open EPI.Incidence.Coble.TwistedNode
variable {m : ℕ} {M : Z.Modules} {x : Z} {b' : Fin 2}
    {c : CompletedNode K M x m} {hx : x ∈ N} {l : ℕ → ℤ} {F : LineCover.Frame M D.O (Fin (m+1))}
open EPI.Incidence.Coble.TwoWeights.BinaryFrame (shrink)
variable {W : Z.Opens}

theorem ChartOverlap.nonempty (d : ChartOverlap A β φ) : Nonempty d.W := by
  by_contra h
  have e : d.W = ⊥ := le_bot_iff.mp fun y hy => (h ⟨⟨y,hy⟩⟩).elim
  have : Subsingleton Γ(Z,d.W) := by rw [e];infer_instance
  have t := congrArg d.γ (Subsingleton.elim 0 1)
  rw [map_zero,map_one] at t
  exact zero_ne_one t

theorem ChartOverlap.matrix [M.IsQuasicoherent] (d : ChartOverlap A (c.coarse hx b') φ)
    (v : Matches c hx b' F l) : Coefficients c hx b' d.j d.k F l := by
  obtain ⟨δ,h⟩ := v
  refine ⟨δ,fun r => ?_⟩
  obtain ⟨i,t,e⟩ := clear_vector d.n d.t d.k d.eq (shrink M d.j (F r))
  exact ⟨d.t^i,t,by rw [map_pow];exact pow_ne_zero _ d.nonzero_on_cover,e,
    h d.j d.k (d.eq.symm ▸ d.n.basicOpen d.t) d.nonempty _ _ _ e⟩

theorem coarse_eq_read {f g : Spec (.of (PowerSeries K)) ⟶ Z}
    (t : Completion.PairedAt x f g) (u : c.e = t.equiv) (h : x ∈ N) :
    c.coarse h 0 = Completion.read f (V:=N) (t.left.symm ▸ h) ∧
    c.coarse h 1 = Completion.read g (V:=N) (t.right.symm ▸ h) := by
  constructor
  · apply RingHom.ext
    intro a
    unfold CompletedNode.coarse CompletedNode.germs
    rw [u]
    exact (t.branches h a).1
  apply RingHom.ext
  intro a
  unfold CompletedNode.coarse CompletedNode.germs
  rw [u]
  exact (t.branches h a).2
end

end
end EPI.FastChain.Coordinate
