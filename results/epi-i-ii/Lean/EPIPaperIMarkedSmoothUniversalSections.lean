import EPIPaperIMarkedSmoothUniversalJets
import EPIPaperIMarkedSmoothKernelCriterion

/-! All sections of the strict line, even along nilpotent marked directions, are read by one coefficient. -/
namespace EPI.Incidence.Coble.MarkedSmooth
noncomputable section
set_option autoImplicit false
open IsLocalRing MarkedSlice
open scoped KaehlerDifferential

open AlgebraicGeometry CategoryTheory
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.Cusp EPI.Incidence.Coble.Transverse EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.Bridge
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix
open EPI.Incidence.Coble.ProjectiveMarks EPI.Incidence.Coble.BlowCenter
open EPI.Incidence.Coble.Hartogs EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.PlaneBase
open EPI.PolynomialJet
open scoped AlgebraicGeometry
universe u
variable {K : Type u} [Field K] {v : Ten → K × K} {f s : Bin K}

attribute [local instance] Hartogs.over
variable {A : Type u} [CommRing A] {b : Ten → A × A}
variable {ρ : A →+* K} {al : K →+* A}
variable {d : ℕ} {a : Div} {i : CoeffCol a} {M : Complement K a d}

attribute [local instance] RingHom.ker_isPrime

theorem universal_sections (e : Function.Injective v) (h : Panel v a i M)
    (σ : Base v →+* A) :
    ∃ E : Γ(Hartogs.strict (reduceMarks σ (family v)) a,⊤) ≃ₗ[A]
      ↥((near v a).map σ).annihilator,
      ∀ s, (E s).val = columnOf (universal_apart e σ) a s i := by
  have p : Pivot ((jetMatrix (family v) a).map (origin v)) i := by
    rw [jetMatrix,jet_map,base_point]
    exact pivot_at h
  have u := kernel_coefficient σ (taken _ (atMarks_surj v)) (local_unit v) p
  have eqn : ((jetMatrix (family v) a).map σ).mulVecLin = jetRows a (reduceMarks σ (family v)) := by
    rw [jetMatrix,jet_map]
    exact LinearMap.ext (LinearMap.toMatrix'_mulVec _)
  rw [eqn] at u
  obtain ⟨E,r⟩ := u
  rw [near,local_locus]
  exact ⟨(kernelEquiv (universal_apart e σ) a).trans E,fun _ => r _⟩

end
end EPI.Incidence.Coble.MarkedSmooth
