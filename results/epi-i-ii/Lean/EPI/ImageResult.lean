import EPI.ImageLineSection

/-! Part I, Lemma 2.2. A single characteristic-zero configuration with prime equation, inverse, complete fibers, ten ordinary nodes, and prescribed incidence differentials. -/
namespace EPI.Incidence.Image
noncomputable section
set_option autoImplicit false
open MvPolynomial Finset Module
variable {K : Type*} [Field K] {x : Point K} {F : H 3 K} {P : Fin 3 → K}

/-- A coordinate formulation of a rational ten-nodal sextic. Projective
equality is expressed by minors. The inverse forms have degree four. -/
structure NodalSextic (x : Point K) (F : H 3 K) : Prop where
  equation : Equation x F
  six : F.totalDegree = 6
  integral : Prime F
  ideal : RingHom.ker (pull x).toRingHom = Ideal.span {F}
  inverse : ∃ r : H 2 K, r ≠ 0 ∧ r.IsHomogeneous 23 ∧ ∃ q, Inverse x r q
  onto : ∀ P, eval P F = 0 → ∃ u, u ≠ 0 ∧ Parallel P (atPair x u)
  distinct : ∀ i j, Parallel (mark x i) (mark x j) → i = j
  singular : ∀ P, (eval P F = 0 ∧ ∀ j, eval P (pderiv j F) = 0) ↔ OnMark x P
  ordinary : ∀ P, P ≠ 0 → (Ordinary F P ↔ OnMark x P)
  fibers : ∀ u, u ≠ 0 → ∀ i, Parallel (atPair x u) (mark x i) ↔
    ∃ b, Parallel u (branch x (i,b))
  off : ∀ u v, eval u (conductor x) ≠ 0 → v ≠ 0 →
    Parallel (atPair x u) (atPair x v) → Parallel u v
  section_line : ∃ c : K, c ≠ 0 ∧ trace F = X 1^2 * (C c * residual x)
  restrictions : ∀ d, 4 ≤ d → LinearMap.range (restrict x d) = matched x d

structure Configuration (x : Point K) : Prop where
  marked : Marked.Properties x
  curve : ∃ F, NodalSextic x F
  simple : ∀ i, diff (boundary x i) (residual x) ![1,0] ≠ 0
  contacts : Separate (spot x)
  unramified : ∀ j, Unramified (spot x j)
  pairs : ∀ n u, Parallel (pencil u) (pencil (spot x (n,false))) ↔
    ∃ b, Parallel u (spot x (n,b))
  different : ∀ m n, Parallel (pencil (spot x (m,false))) (pencil (spot x (n,false))) → m = n

variable [CharZero K]

theorem Equation.nodal (a : Equation x F) (o : Marked.Open x)
    (s : value Marked.system x = 0) : NodalSextic x F :=
  ⟨a,a.degree_six,a.prime o s,a.ideal o s,birational o s,fun _ => a.surjective o s,
   fun _ _ => mark_injective o s,fun _ => a.singular_iff o s,fun _ => a.ordinary_iff o s,
   fun _ => mark_fiber o s,fun _ _ => unique_away o s,a.restriction o s,
   fun _ => normalization o s⟩

theorem configuration (h : Marked.Properties x) : Configuration x := by
  have o := h.conditions
  have s := h.equations
  obtain ⟨p,u⟩ := sextic o s
  exact ⟨h,⟨p,u.nodal o s⟩,residual_simple o,spot_sep o,spot_unramified o s,
    spot_fiber o s,fun _ _ => distinct_fibers o s⟩

theorem field : Configuration Marked.modelPoint := configuration Marked.over_number_field

theorem realization (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] :
    Configuration (Marked.marked K) := configuration (Marked.marked_data K)

theorem complex : Configuration (Marked.marked ℂ) := realization ℂ

end
end EPI.Incidence.Image
