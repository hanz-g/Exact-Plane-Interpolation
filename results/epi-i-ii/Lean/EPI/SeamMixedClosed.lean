import EPI.SeamMixedMinors

/-! A pointwise projective identity of primitive vectors descends to a reduced finite type algebra. -/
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

variable {r₀ : ℕ} {x y : Fin r₀ → A}
variable [IsAlgClosed K] [Algebra.FiniteType K A]

theorem span_open (h : ∀ ψ : A →ₐ[K] K, ψ ∘ x ≠ 0) : Ideal.span (Set.range x) = ⊤ := by
  apply SplitSections.point_span (K:=K)
  intro ψ
  obtain ⟨i,g⟩ := Function.ne_iff.mp (h ψ)
  exact ⟨x i,Ideal.subset_span (Set.mem_range_self i),g⟩

theorem from_points [IsReduced A]
    (h : ∀ ψ : A →ₐ[K] K, ψ ∘ x ≠ 0 ∧ ψ ∘ y ≠ 0 ∧ Parallel (ψ ∘ x) (ψ ∘ y)) :
    Proportional x y := by
  apply by_minors (span_open (K:=K) fun ψ => (h ψ).1) (span_open (K:=K) fun ψ => (h ψ).2.1)
  intro i j
  apply SplitSections.point_equal (K:=K)
  intro ψ
  rw [map_mul,map_mul]
  exact (h ψ).2.2 i j
end
end EPI.Incidence.Coble.MixedInverse
