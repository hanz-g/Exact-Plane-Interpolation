import EPI.NormalArcSlow

/-! The plane-model cusp bound along any arc passing the two first-order tests. Effectivity of the slow system suffices. No existence or primality hypothesis on the fast member enters. -/
namespace EPI.Incidence.Coble.Normal
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked
open EPI.Incidence.Coble.Cusp
open EPI.Incidence.Coble.Torsion
variable {K L S : Type*} [Field K] [Field L] [CommRing S]

open EPIOneMarkedRees MvPolynomial EPI.PolynomialJet
variable {p : Place S K L} {f r : R K} {g s : R L} {a : Div}
    {v : Ten → K × K} {w : Ten → L × L}

open Image EPI.Leading
variable {e : FieldOfDefinition →+* K}

variable {d m n : ℕ} {P : K × K} {Q : L × L} {U : Vec K}

variable {σ : PowerSeries K →+* L}

variable {u : Motion K} {x dx : K} {h : Function.Injective σ}
open EPIShared.ActualAtSitesMatrix Module

variable {j ℓ : R K} {F : H 3 K}

variable [CharZero K] [IsAlgClosed K] {A : Arc p}

theorem Test.exclude [IsAlgClosed L] (t : ArcMotion A (site (point e)) w u)
    (h : Actual (site (point e)) J j) (r : Test (point e) j u)
    (b : Effective w slow) (c : Component w a) (l : projection a = n • ray) :
    Kdot a ≤ 0 := by
  by_contra! k
  obtain ⟨_,_,d,_⟩ := primitive.null_prime t.marks (strict t h r.transverse) c k l
  have z := c.effective
  rw [d,minus] at z
  exact (r.systems t h b).2.2 z

structure CuspFiber (p : Place S K L) (x : Point K) (w : Ten → L × L) : Prop where
  marks : MarkedPair p (site x) w
  strict_bound : StrictBound w
  sextic : ¬Effective w J
  slow_dim : h0 w slow = 1
  slow_prime : ∃ s, Actual w slow s ∧ Prime s
  pencil : NormalPencil p x w
  decic_dim : h0 w decic = 2
  empty : ¬Effective w partner
  exclude : ∀ ⦃a n⦄, Component w a → projection a = (n:ℕ) • ray → Kdot a ≤ 0

theorem Test.fiber [IsAlgClosed L] (t : ArcMotion A (site (point e)) w u)
    (h : Actual (site (point e)) J j) (r : Test (point e) j u)
    (b : Effective w slow) : CuspFiber p (point e) w := by
  have s := strict t h r.transverse
  obtain ⟨q,m,y⟩ := r.systems t h b
  exact ⟨t.marks,s,no_sextic t h r.transverse,slow_unique t.marks b,slow_equation b s,
    q,m,y,fun _ _ c d => r.exclude t h b c d⟩

theorem one_moving [IsAlgClosed L] (e : FieldOfDefinition →+* K)
    (h : Function.Injective σ) :
    ∃ u, FixedNine u ∧ CuspFiber (seriesPlace h) (point e)
      (linearArc σ (site (point e)) u) := by
  obtain ⟨F,z⟩ := sextic (opens e) (point_solves e)
  obtain ⟨u,l,_,a⟩ := single_motion e z
  have b := impose (by rw [two_sections e σ l];decide)
  exact ⟨u,l,a.fiber (line_motion h _ _) (affine_sextic e z).1 b⟩

end
end EPI.Incidence.Coble.Normal
