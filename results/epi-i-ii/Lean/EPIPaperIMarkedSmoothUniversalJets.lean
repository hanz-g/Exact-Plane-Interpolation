import EPIPaperIMarkedSmoothUniversalVector
import EPIPaperIMarkedSmoothIntrinsic

/-! One coefficient vector, uniformly on all marked base changes. No flatness of the test ring is required. -/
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

abbrev near (v : Ten → K × K) (a : Div) :=
  extend (atMarks v) (locus K a)

theorem universal_apart (e : Function.Injective v) (σ : Base v →+* A) :
    Separated (coordinates (reduceMarks σ (family v))) := by
  intro j k n
  obtain ⟨l,u⟩ := stays_apart e (local_unit v) (base_point v) n
  have w := u.map σ
  rw [map_sub] at w
  refine ⟨l,?_⟩
  fin_cases l <;> exact w

theorem universal_jets (h : Panel v a i M) :
    ∃ z : CoeffCol a → Base v, z i = 1 ∧
      near v a = Ideal.span (Set.range (jetRows a (family v) z)) ∧
      ∀ {S : Type u} [CommRing S] (σ : Base v →+* S) (x : CoeffCol a → S),
        jetRows a (reduceMarks σ (family v)) x = 0 ↔
          x = x i • (σ ∘ z) ∧ x i ∈ ((near v a).map σ).annihilator := by
  have p : Pivot ((jetMatrix (family v) a).map (origin v)) i := by
    rw [jetMatrix,jet_map,base_point]
    exact pivot_at h
  obtain ⟨z,c,j,r⟩ := one_vector.{u} (taken _ (atMarks_surj v)) (local_unit v) p
  rw [jetMatrix,LinearMap.toMatrix'_mulVec] at j
  unfold near
  rw [local_locus]
  refine ⟨z,c,j,?_⟩
  intro S _ σ x
  have t := r σ x
  rw [jetMatrix,jet_map,LinearMap.toMatrix'_mulVec] at t
  exact t

end
end EPI.Incidence.Coble.MarkedSmooth
