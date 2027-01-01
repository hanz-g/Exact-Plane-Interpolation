import EPI.SeamSplitRadial

/-! A repeated irreducible factor would force infinitely many singularities. The original principal center ring is reduced. -/
namespace EPI.Incidence.Coble.SplitSections
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.Moments EPI.Incidence.Coble.LabelFrame EPI.Incidence.Coble.NewtonFrame
open EPIOneMarkedRees EPI.PolynomialJet Bridge
open EPI.Incidence.Coble.FastContacts EPI.Incidence.Coble.NodeLocal EPI.Incidence.Coble.ReesChange
open EPI.Incidence.Coble.CenterMeet EPI.Incidence.Coble.LocalDisk EPI.Incidence.Coble.FastSmooth
variable {K A : Type*} [Field K] [CommRing A]
variable {e : FieldOfDefinition →+* K} {D : Expansion K 11} {E : Expansion K 1}
variable {M : Frame K} {z ν : Fin 2 → K} {x y : K}

variable {D' : Expansion K 11} {E' : Expansion K 1} {z' ν' : Fin 2 → K} {x' y' a b : K}

variable {N : Frame K} {j : Fin 11}

open MvPolynomial

open EPI.Incidence.Coble.PlaneBlowup EPI.Incidence.Coble.PlaneOverlap EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.ValuedArc Image FastCurve
variable {w : Fin 2 → PowerSeries K} {p : K × K} {i : Fin 2} {m n : ℕ} {g : Plane K}

open SeamAffine
variable {bad : (Fin 2 → K) → Prop} {F G : Bin K}

structure Basis (e : FieldOfDefinition →+* K) (D : Expansion K 11) (E : Expansion K 1)
    (bad : (Fin 2 → K) → Prop) : Prop where
  nonzero : residualBase D ≠ 0
  few : ∃ holes : Ten → Fin 2 → K, ∀ z, bad z → ∃ j, z = holes j
  smooth : ∀ z, ¬ bad z → ¬ Singular z (residualBase D)
  located : ∀ z, ¬ bad z → eval z (residualBase D) = 0 → ∃ ν, Located e D E z ν

theorem double_singular (p : eval z G = 0) (l : G*G ∣ F) : Singular z F := by
  obtain ⟨H,rfl⟩ := l
  exact ⟨by simp [p],fun i => by simp only [pderiv_mul,map_add,map_mul,p,zero_mul,mul_zero,add_zero]⟩

theorem Basis.squarefree [IsAlgClosed K] (q : Basis e D E bad) : Squarefree (residualBase D) := by
  obtain ⟨u,k⟩ := q.few
  intro g t
  have a : g ≠ 0 := left_ne_zero_of_mul (ne_zero_of_dvd_ne_zero q.nonzero t)
  apply unit_of_few a (u:=u)
  intro z h
  apply k
  by_contra r
  exact q.smooth z r (double_singular h t)

abbrev CenterRing (D : Expansion K 11) := Bin K ⧸ Ideal.span {residualBase D}

theorem Basis.reduced [IsAlgClosed K] (q : Basis e D E bad) : IsReduced (CenterRing D) :=
  (Ideal.isRadical_iff_quotient_reduced _).mp (isRadical_iff_span_singleton.mp q.squarefree.isRadical)
end
end EPI.Incidence.Coble.SplitSections
