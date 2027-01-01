import EPIPaperIMarkedSmoothSectionTest

/-! The complete local lifting functor is represented by the jet test over the twenty-dimensional marked base. -/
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

abbrev quotientMarks (v : Ten → K × K) (J : Ideal (Base v)) :=
  reduceMarks (Ideal.Quotient.mk J) (family v)

def sectionTest (v : Ten → K × K) (a : Div) (J : Ideal (Base v))
    (h : J ≤ RingHom.ker (origin v)) :=
  PrimitiveSection (quotientMarks v J) a (point h)

theorem local_unit (v : Ten → K × K) (x : Base v) (h : origin v x ≠ 0) : IsUnit x :=
  unit (atMarks v) x (atMarks_surj v) h

theorem quotient_apart (e : Function.Injective v) (h : J ≤ RingHom.ker (origin v)) :
    Separated (coordinates (quotientMarks v J)) :=
  stays_apart e (residue_unit (local_unit v) h) (base_point v)

theorem jet_represents (e : Function.Injective v) (h : Panel v a i M) :
    MarkedSmooth.Represents (origin v) (sectionTest v a) (jetMatrix (family v) a) := by
  refine ⟨⟨i,?_⟩,fun J u => ?_⟩
  · rw [jetMatrix,jet_map,base_point]
    exact pivot_at h
  rw [jetMatrix,jet_map]
  exact primitive_section (quotient_apart e u) _ _

end
end EPI.Incidence.Coble.MarkedSmooth
