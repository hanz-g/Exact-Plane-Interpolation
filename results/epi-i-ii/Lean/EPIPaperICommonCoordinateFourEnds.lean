import EPIPaperICommonCoordinateBasisOnOverlap

/-! I, §7.1. The marked coordinate supplies all scalar and overlap tests of the rank bound. -/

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
/-! I, §7.1. Read both types of branch tests from the indicated change of frame. -/
open EPI.Incidence.Coble.AlgebraicGerm.FastModel
variable {b : Z ⟶ Spec (.of K)} {D : FourPoint ρ p b}
open Pole FirstRank
open EPI.Incidence.Coble.TwoWeights.BinaryFrame (baseMap)
variable {N : Z.Opens} {β : Γ(Z,N) →+* PowerSeries K} {A : Reciprocal D}
    {φ : K[X] →+* LaurentSeries K}
open EPI.Incidence.Coble.TwistedNode
variable {m : ℕ} {M : Z.Modules} {x : Z} {b' : Fin 2}
    {c : CompletedNode K M x m} {hx : x ∈ N} {l : ℕ → ℤ} {F : LineCover.Frame M D.O (Fin (m+1))}
open EPI.Incidence.Coble.TwoWeights.BinaryFrame (shrink)
variable {W : Z.Opens}
variable [M.IsQuasicoherent]

theorem finite_at (i : Fin 3) (n : IsAffineOpen N)
    (h : (A.branch i ≫ D.ν) (closedPoint (PowerSeries K)) ∈ N)
    (r : c.coarse hx b' = Completion.read (A.branch i ≫ D.ν) h)
    (v : Matches c hx b' F l) :
    ∃ t : Side F A.α c b' l, t.finite (A.z i) := by
  have g : Nonempty (ChartOverlap A.toChart (c.coarse hx b') (taylorMap (A.z i))) := by
    rw [r]
    exact chart_overlap n h (taylor_inj _) (A.branch_generic i)
  exact g.some.to_finite (g.some.matrix v)

theorem infinite_at (n : IsAffineOpen N)
    (h : (A.lastBranch ≫ D.ν) (closedPoint (PowerSeries K)) ∈ N)
    (r : c.coarse hx b' = Completion.read (A.lastBranch ≫ D.ν) h)
    (v : Matches c hx b' F l) :
    ∃ t : Side F A.α c b' l, t.infinite := by
  have g : Nonempty (ChartOverlap A.toChart (c.coarse hx b') (reverseMap K one_ne_zero)) := by
    rw [r]
    exact chart_overlap n h (reciprocal_relation K).other A.last_generic
  exact g.some.to_infinite (g.some.matrix v)
end

section
/-! I, §7.1. Assemble all four ends for the rank bound. -/
open EPI.Incidence.Coble.AlgebraicGerm.FastModel
variable {b : Z ⟶ Spec (.of K)} {D : FourPoint ρ p b}
open FirstRank Pole
namespace Reciprocal
variable [IsSeparated ρ] [IsSeparated b] (A : Reciprocal D)
  {M : Z.Modules} [M.IsQuasicoherent] {m : ℕ} {F : LineCover.Frame M D.O (Fin (m+1))}
  {H : Branches} {E : ℤ} {U V : Z.Opens}

/-- Scalar coordinates, principal opens and cleared basis vectors are consequences
of the coarse family. Only the two local module charts and their transitions remain. -/
theorem ends (c : CompletedNode K M (longPoint D) m)
    (d : CompletedNode K M (shortPoint D) m)
    (a : c.e = A.longPair.equiv) (z : d.e = A.shortPair.equiv)
    (i : c.s.m = H.index 0 ∧ c.s.m = H.index 1 ∧ d.s.m = H.index 2)
    (u : IsAffineOpen U) (v : IsAffineOpen V) (s : longPoint D ∈ U) (t : shortPoint D ∈ V)
    (f₀ : Matches c s 0 F (H.left 0)) (f₁ : Matches c s 1 F (H.left 1))
    (f₂ : Matches d t 0 F (H.left 2))
    (f₃ : Matches d t 1 F (fun j => H.index 2 * E + H.last j)) :
    Nonempty (FourEnds F A.α H E) := by
  obtain ⟨u₀,u₁⟩ := coarse_eq_read A.longPair a s
  obtain ⟨u₂,u₃⟩ := coarse_eq_read A.shortPair z t
  exact ⟨⟨A.aff,longPoint D,shortPoint D,
    point_closed (b:=b) (p:=D.q 0 ≫ D.ν) (by rw [Category.assoc,D.base,D.rational]),
    point_closed (b:=b) (p:=D.q 2 ≫ D.ν) (by rw [Category.assoc,D.base,D.rational]),
    fun y l r => (D.mem y).mpr ⟨l,r⟩,c,d,i,finite_at (A:=A) 0 u _ u₀ f₀,
    finite_at (A:=A) 1 u _ u₁ f₁,finite_at (A:=A) 2 v _ u₂ f₂,
    infinite_at (A:=A) v _ u₃ f₃⟩⟩

end Reciprocal
end

end
end EPI.FastChain.Coordinate
