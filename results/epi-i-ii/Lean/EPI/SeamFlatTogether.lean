import EPI.SeamFlatSpecial

/-! One open on the base plane for both curves and both normal faces. The same proof works on every smaller principal open. -/
namespace EPI.Incidence.Coble.SeamFlat
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.PlaneBlowup EPI.Incidence.Coble.FastSmooth
open EPI.Incidence.Coble.NodeLocal EPI.Incidence.Coble.LocalDisk EPI.Incidence.Coble.ReesChange
open EPI.Incidence.Coble.Overlap EPI.Incidence.Coble.Normal EPI.Incidence.Coble.FastContacts
open EPI.Incidence.Coble.PlaneOverlap EPI.Incidence.Coble.CenterMeet
open EPIOneMarkedRees EPI.PolynomialJet Bridge
variable {K L : Type*} [Field K] [Field L] {A B R : Type*} [CommRing A] [CommRing B] [CommRing R]
variable {m n : ℕ} {j h a b d u v f g x : A} {σ : A →+* B}

open Polynomial
variable {P Q D : Polynomial A} {J : A}

variable {S : Expansion K m} {z : Fin 2 → K}

variable {d₀ : Bin K} {i : Face}

structure FaceProperties (S : Expansion K m) (d : Bin K) (i : Face) : Prop where
  domain : IsDomain (Surface i S)
  ambient_flat : Module.Flat (PowerSeries K) (Surface i S)
  regular_total : IsRegular (onFace i S (divisor i S))
  regular_special : IsRegular
    (localized (residue K (space i S)) (C d) (residue K (divisor i S)))
  flat : Module.Flat (PowerSeries K) (OpenRing S d i)
  closure : ∀ x, Near (strictIdeal S i) (denominator d) x ↔
    ∃ n : ℕ, Near (totalIdeal S i) (denominator d) (vertical K ^ n * x)

theorem FlatPatch.enlarge {u : Bin K} (p : FlatPatch S d₀) (k : d₀ ∣ u) (i : Face) :
    FaceProperties S u i := by
  have t := (p.test i).enlarge (map_dvd C k)
  have l := p.base_ne
  have q := surface_ne l i
  refine ⟨surface_domain l i,surface_flat l i,cartier l p.leading_ne i,t.regular,?_,
    strict_closure l i ?_⟩
  · apply (specializes K).flat q
    rw [denominator_spec]
    exact t
  apply (specializes K).clears q
  rw [denominator_spec]
  exact t

variable {F : Expansion K 11} {E : Expansion K 1}

structure Together (F : Expansion K 11) (E : Expansion K 1) (d : Bin K) : Prop where
  same : E.base = F.base
  covers : ∀ z, Both F E z → MvPolynomial.eval z d ≠ 0
  fast : ∀ i, FaceProperties F d i
  slow : ∀ i, FaceProperties E d i

theorem together (p : Both F E z) : ∃ d, Together F E d := by
  obtain ⟨a,v⟩ := patch_exists p.2.1
  obtain ⟨b,w⟩ := patch_exists p.2.2
  refine ⟨a*b,p.1,?_,v.enlarge (dvd_mul_right ..),w.enlarge (dvd_mul_left ..)⟩
  intro z h
  rw [map_mul]
  exact mul_ne_zero (v.contains _ h.2.1) (w.contains _ h.2.2)
end
end EPI.Incidence.Coble.SeamFlat
