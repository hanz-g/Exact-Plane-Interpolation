import EPI.SeamMixedProportion

/-! The plane and the ten angular pairs jointly detect equality of projective parameters over every algebra. -/
namespace EPI.Incidence.Coble.MixedInverse
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPIOneMarkedRees EPI.PolynomialJet Image MvPolynomial
open EPI.Incidence.Coble.NormalBase
variable {K A B : Type*} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
variable {e : FieldOfDefinition →+* K} {x : Point K} {j : Ten} {n : Node}
variable {p : K × K} {F G : H 3 K} {d : ℕ} {Q : Quartics (point e)}
variable {u v w : Fin 2 → A} {P R : Fin 3 → A} {a b c : A} {i k : Fin 2}
variable {I : Ideal A} {r s : Branch}

def Same (e : FieldOfDefinition →+* K) (u v : Fin 2 → A) :=
  Proportional (plane e u) (plane e v) ∧ ∀ j, Proportional (heading e j u) (heading e j v)

theorem preserves (e : FieldOfDefinition →+* K) (p : Proportional u v) : Same e u v := by
  obtain ⟨c,t,rfl⟩ := p
  exact ⟨⟨c^6,t.pow _,funext fun j => MixedInverse.scale (V_degree (point e) j) v c⟩,
    fun j => ⟨c^4,t.pow _,funext fun i => MixedInverse.scale (numerator_hom e j i) v c⟩⟩

theorem mixed_equality (Q : Quartics (point e)) (p : Same e u v) (j : Ten) (i : Fin 2) :
    ∃ c : A, IsUnit c ∧ ∀ k, weight e j u * u i ^ 3 * u k =
      c * (weight e j v * v i ^ 3 * v k) := by
  obtain ⟨a,g,r⟩ := p.1
  obtain ⟨b,d,t⟩ := p.2 j
  refine ⟨a^3*b,(g.pow _).mul d,fun k => ?_⟩
  rw [← recovered Q,← recovered Q,r,t,Mixed.scale]

theorem reflects (Q : Quartics (point e)) (h : IsCoprime (u 0) (u 1))
    (k : IsCoprime (v 0) (v 1)) (p : Same e u v) : Proportional u v := by
  apply (proportional_iff h k).mpr
  apply sub_eq_zero.mp
  apply cancel_entries e h
  intro j i
  obtain ⟨a,_,t⟩ := mixed_equality Q p j i
  rw [entry]
  linear_combination u i * v 1 * t 0 - u i * v 0 * t 1

theorem faithful [CharZero K] (e : FieldOfDefinition →+* K)
    (h : IsCoprime (u 0) (u 1)) (k : IsCoprime (v 0) (v 1)) :
    Same e u v ↔ Proportional u v := ⟨reflects (quartics e) h k,preserves e⟩
end
end EPI.Incidence.Coble.MixedInverse
