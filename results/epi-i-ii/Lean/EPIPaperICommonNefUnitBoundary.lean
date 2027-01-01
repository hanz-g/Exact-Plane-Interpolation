import EPIPaperICommonNefOutside

/-! Unit nef rays lie on the boundary even with the full geometric tests. -/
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
variable [X.IsProjectiveOver K] [IsIntegral X] [SmoothOfRelativeDimension 2 (X ↘ Spec (.of K))]
    (P : Marks ι X) {I : X.IdealSheafData}

open Filter Topology EPI.Quartet.Asymptotic
variable {K P} {U : Set (ι → ℝ)} {r : ℝ}


theorem Standard.boundary (h : Standard K P)
    (u : ∀ i, 0 ≤ w i) (s : ∑ i, w i ^ 2 = 1) (v : Nef K P w) :
    ((1:ℝ),w) ∈ frontier (cone K P) := by
  refine ⟨subset_closure ((at_one K P w).mpr v),?_⟩
  intro m
  have a : Tendsto (fun t : ℝ => (t,w)) (𝓝[<] 1) (𝓝 (1,w)) :=
    (continuous_id.prodMk continuous_const).continuousWithinAt
  obtain ⟨t,g,l⟩ := ((a.eventually_mem (mem_interior_iff_mem_nhds.mp m)).and
    (eventually_mem_nhdsWithin (s:=Set.Iio 1))).exists
  exact (show t < 1 from l).not_ge (h.cone_lower u s g)

theorem ExactCone.frontier (a : ExactCone K P U) (p : Standard K P)
    (z : w ∈ closure U) :
    ((1:ℝ),w) ∈ frontier (cone K P) ∧ (∑ i, w i ^ 2) = 1 := by
  have e : BiranII.radius w = 1 := closure_minimal
    (t:=fullSphere ι) (fun _ l => (a.1.1 l).2) compact_sphere.isClosed z
  have u (i : ι) : 0 ≤ w i := closure_minimal (t:={x : ι → ℝ | 0 ≤ x i})
    (fun _ l => ((a.1.1 l).1 i).le) (isClosed_le continuous_const (continuous_apply i)) z
  have s : (∑ i, w i ^ 2) = 1 := (sphere_equiv _).mp e
  exact ⟨p.boundary u s (a.nef_closure p z),s⟩

end
end EPI.Incidence.Coble.GeometricNef
