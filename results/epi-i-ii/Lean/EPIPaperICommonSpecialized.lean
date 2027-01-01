import EPIPaperICommonCentralRead

/-! Specialization as a subspace of actual sections, read by the closed immersion. Its dimension agrees with the generic rank along the chosen arc. -/
namespace EPI.Incidence.Coble.TwoWeights.Disk
open AlgebraicGeometry CategoryTheory
open EPI.Incidence.Marked hiding X
open AlgebraicGeometry.Scheme.Modules
open ProjectiveMarks BlowCenter BlowBase Hartogs
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix
open BiranII Module IntegralSpecialization
open Bridge Seam Smoothing MarkedSlice PowerSeries
open scoped AlgebraicGeometry
noncomputable section
set_option autoImplicit false
universe u
attribute [local instance] Hartogs.over
variable {K : Type u} [Field K] {b : Ten → PowerSeries K × PowerSeries K}
variable (e : Function.Injective (centres b)) {D T A B : Div} {x y : coeffRing K} {q p a c w : ℕ}

open CentralJets Cusp Germ MarkedCharts

attribute [local instance 2100] Field.toCommRing
variable {v : Ten → K × K} {W : Variables → PowerSeries K} {f s : Bin K}
  {r : TestRow fast → K} {l : TestRow slow → K}

def specialized (e : Function.Injective (centres b)) (D : Div) :=
  (extending D b).comap (plane e D)

theorem specialized_iff (D : Div) :
    ∃ j : Γ(strict b D,⊤) → Γ(strict (centres b) D,⊤), ByRestriction constantCoeff D j ∧
      ∀ g, g ∈ specialized e D ↔ ∃ u, j u = g :=
  extends_iff e D

def specializePlane (D : Div) : specialized e D ≃ₗ[K] extending D b := by
  let F : specialized e D →ₗ[K] extending D b :=
    ((plane e D).domRestrict _).codRestrict _ fun g => g.property
  refine LinearEquiv.ofBijective F ⟨fun _ _ h =>
    Subtype.ext (plane_injective e D (congrArg (fun a : extending D b => a.val) h)),?_⟩
  intro a
  have h : a.val ∈ sections (centres b) D := extending_special D b a.property
  obtain ⟨g,hg⟩ := (planeEquiv e D).surjective ⟨a.val,h⟩
  have x : plane e D g = a.val := congrArg Subtype.val hg
  exact ⟨⟨g,show plane e D g ∈ extending D b from x.symm ▸ a.property⟩,Subtype.ext x⟩

theorem specialized_dim (D : Div) :
    finrank K (specialized e D) = planeDim (ordersOf D) (reduceMarks (inc K) b) (D.1.toNat+1) ∧
    genericDim (ordersOf D) (D.1.toNat+1) ≤ finrank K (specialized e D) := by
  rw [(specializePlane e D).finrank_eq]
  exact ⟨extending_dimension _ _,extending_lower _ _⟩

theorem specialized_le (D : Div) (w : ℕ) : specialized e D ≤ imageAt e D w := by
  intro z hz
  have h := extending_le_residues D b w hz
  rw [← on_image e] at h
  obtain ⟨u,m,r⟩ := h
  exact plane_injective e _ r ▸ m

end
end EPI.Incidence.Coble.TwoWeights.Disk
