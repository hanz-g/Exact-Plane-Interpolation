import EPIPaperICommonNefOutwardCriterion

/-! Compact uniform exactness on the given surface only needs to be used at the outward degree. -/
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
variable (K : Type u) [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]

open EPI.Directional BiranII EPIShared.ActualAtSitesMatrix
variable {ι : Type*} [Fintype ι] {w : ι → ℝ}

open scoped Classical
open Filter Topology EPI.Quartet.Asymptotic
variable (P : Marks ι X) {U : Set (ι → ℝ)}


def ExactCone (U : Set (ι → ℝ)) : Prop :=
  sphereOpen U ∧ ∀ S, IsCompact S → S ⊆ U → ∃ M : ℝ,
    ∀ m : ι → ℕ, (∀ i, 0 < m i) → M ≤ BiranII.radius (realOrders m) →
      unitOrder (realOrders m) ∈ S → ∀ d : ℕ,
        (betti K (system P d m) 0 : ℤ) = max 0 (expected d m)

variable {K P}

theorem ExactCone.eventually_empty (h : ExactCone K P U) (a : w ∈ U) :
    ∀ᶠ t : ℕ in atTop, betti K (system P t (outward w t)) 0 = 0 := by
  have z := h.1.1 a
  have u : ∀ i, 0 ≤ w i := fun i => (z.1 i).le
  have s : (∑ i, w i ^ 2) = 1 := (sphere_equiv w).mp z.2
  obtain ⟨O,o,e⟩ := h.1.2
  obtain ⟨C,c,b,k⟩ := exists_mem_nhds_isClosed_subset
    (o.mem_nhds (show w ∈ O from (e ▸ a : w ∈ fullSphere ι ∩ O).2))
  obtain ⟨M,g⟩ := h.2 _ (compact_sphere.inter_right b) (by
    rw [e]; exact Set.inter_subset_inter_right _ k)
  have r := outward_direction u s
  filter_upwards [r.eventually_mem (inter_mem_nhdsWithin _ c),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop M)] with t l j
  have v := g (outward w t) (fun i => by unfold outward; omega) (le_trans j (outward_size u s t))
    ⟨(sphere_equiv _).mpr l.1.1,l.2⟩ t
  have y := outward_length u s t
  unfold expected at v
  omega

theorem ExactCone.tests (h : ExactCone K P U) (a : w ∈ U) : EmptyTests K P w := by
  intro M
  exact ((eventually_ge_atTop M).and (h.eventually_empty a)).exists

end
end EPI.Incidence.Coble.GeometricNef
