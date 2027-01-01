import EPIPaperIMarkedSmoothQuotients

/-! On the marked local ring the jet ideal is uniquely determined by the actual lift tests on all local quotients. -/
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

variable {J : Ideal (Base v)}

theorem jet_closed (m : f ∈ sections v a) (c : pack _ f i ≠ 0) :
    jump a (family v) ≤ RingHom.ker (origin v) := by
  rw [← Ideal.map_eq_bot_iff_le_ker,jump,maximal_map,jet_map,base_point]
  refine eq_bot_iff.mpr (maximal_le _ (pack _ f) i (isUnit_iff_ne_zero.mpr c) ?_)
  rw [LinearMap.toMatrix'_mulVec,rows_zero m]
  exact fun _ => Ideal.zero_mem _

theorem intrinsic (e : Function.Injective v) (h : Panel v a i M) (m : f ∈ sections v a)
    (c : pack _ f i ≠ 0) :
    Defines (origin v) (sectionTest v a) (extend (atMarks v) (locus K a)) := by
  rw [local_locus]
  obtain ⟨⟨j,u⟩,r⟩ := jet_represents e h
  exact ⟨jet_closed m c,fun J q =>
    (minor_quotient (taken _ (atMarks_surj v)) (local_unit v) u q).trans (r J q)⟩

theorem model_independence {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {D : Matrix κ ι (Base v)} (h : Defines (origin v) (sectionTest v a)
      (extend (atMarks v) (locus K a)))
    (s : MarkedSmooth.Represents (origin v) (sectionTest v a) D) :
    maximal D = extend (atMarks v) (locus K a) := by
  have t := (h.test _ le_rfl).mp h.closed
  exact (s.defines (taken _ (atMarks_surj v)) (local_unit v) t).unique h

end
end EPI.Incidence.Coble.MarkedSmooth
