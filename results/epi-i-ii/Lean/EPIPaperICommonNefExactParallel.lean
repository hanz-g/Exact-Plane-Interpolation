import EPIPaperICommonNefSingleRay

/-! Interior strictness needs exactness on a single direction in addition to local nefness. No generic minimum is needed for actual dimensions. -/
namespace EPI.Incidence.Coble.GeometricNef
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MonoidalCategory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualSiteTensorSection EPI.ActualOpenDualFrame EPI.ActualNormalConnecting
open BiranII.NativeClosedLineDiagram BiranII.NativeIdealLineMultiplication
open BiranII.NativeClosedIdealLineExact
open TauCeti.AlgebraicGeometry (LineBundleClass InvertibleSheaf)
open TauCeti.AlgebraicGeometry.LineBundleClass (mk mk_eq_mk_iff mk_surjective)
open TauCeti.AlgebraicGeometry.Chow
open scoped AlgebraicGeometry
universe u
open EPI.Directional BiranII EPIShared.ActualAtSitesMatrix
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.Normal Cusp
open EPIPaperI.CriticalProjectiveX0WeightFrame EPIOneMarkedRees
open ProjectiveMarks BlowCenter CentreCohomology Hartogs BlowBase
open TwoWeights.Lattice
attribute [local instance] Hartogs.over MvPolynomial.gradedAlgebra
variable {K : Type u} [Field K] {v : Ten → K × K} (i : Function.Injective v)

variable {w : Ten → ℝ} {U : Set (Ten → ℝ)}
open EPI.Ten.Nagata EPI.Quartet.Asymptotic
variable {b : Ten → ℕ} {d : ℕ}


theorem exact_excludes_parallel (h : ExactCone K (ten i) U) (a : w ∈ U)
    (s : 3 < ∑ j, w j) : NoParallel v w := by
  apply parallel_iff.mpr
  intro d t b r
  obtain ⟨M,p⟩ := h.2 {w} isCompact_singleton (Set.singleton_subset_iff.mpr a)
  obtain ⟨k,l,u,g,e⟩ := ray_multiple (h.1.1 a) t r M
  refine ⟨k,by omega,?_⟩
  have f := p _ u g (Set.mem_singleton_iff.mpr e) (k*d)
  obtain ⟨b₁,b₂⟩ := parallel_arithmetic (h.1.1 a).2 s t r
  have q := null_expected b₁ b₂ l
  rw [ten_sections,expected] at f
  omega

theorem exact_local_nef (h : ExactCone K (ten i) U) :
    ∀ y ∈ U, Coble.Nef v (1:ℝ) y := by
  intro y l
  have u := h.1.1 l
  exact (ten_iff_signed i (fun j => (u.1 j).le) ((sphere_equiv y).mp u.2)).mp
    ((ten_proposition_9_2 i).2 U h y (subset_closure l))

theorem exact_strict (h : ExactCone K (ten i) U) (a : w ∈ U)
    (s : 3 < ∑ j, w j) : StrictlyNef v 1 w :=
  (strict_iff h.1 a (exact_local_nef i h)).mpr (exact_excludes_parallel i h a s)

theorem geometric_interior [Infinite K] (h : ExactCone K (ten i) U) (a : w ∈ U)
    (s : 3 < ∑ j, w j) : Strict i 1 w :=
  geometric_strict i (exact_strict i h a s)

end
end EPI.Incidence.Coble.GeometricNef
