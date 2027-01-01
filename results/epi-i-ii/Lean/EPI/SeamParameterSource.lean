import EPI.SeamParameterOpen

/-! Every parameter is represented on an admissible chart, with no exceptional omission. -/
namespace EPI.Incidence.Coble.ParameterOpen
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open MvPolynomial Image EPI.Incidence.Coble.SplitSections
open EPI.Incidence.Coble.NormalBase EPI.Incidence.Coble.PlaneBlowup
variable {K A B : Type*} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
variable {z w : Fin 2 → K} {a : K}
variable {G : Piece K} {ρ : H 2 K →ₐ[K] A} {σ : Polynomial K →ₐ[K] A}

open EPI.Incidence.Coble.LocalDisk
open EPIOneMarkedRees EPI.PolynomialJet EPI.Incidence.Coble.NodeLocal
variable {e : FieldOfDefinition →+* K} {F : H 3 K} {D : Expansion K 11}
variable {Q : Quartics (point e)} {s : PatchIndex} {i k : Fin 2} {p t : H 2 K}
variable {E : Expansion K 1}
open EPI.Incidence.Coble.PlaneOverlap EPI.Incidence.Coble.FastCurve EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.CenterMeet EPI.Incidence.Coble.FastContacts
variable {v₀ : Ten → Geometric K × Geometric K} {q f : Bridge.Bin (Geometric K)}
variable {Y : FastContacts.Family e v₀ q} {V : LocalDisk.Cover Y f}
variable [CharZero K] [IsAlgClosed K]

omit [CharZero K] [IsAlgClosed K] in
theorem plane_lift {P : Fin 3 → K} (h : P ≠ 0) :
    ∃ (r : Patch) (z : Fin 2 → K), Parallel (vector z r) P := by
  obtain ⟨i,t⟩ := Function.ne_iff.mp h
  obtain ⟨r,g⟩ : ∃ r, PlaneOverlap.axis r = i := by
    fin_cases i
    · exact ⟨.front,rfl⟩
    · exact ⟨.middle,rfl⟩
    exact ⟨.last,rfl⟩
  have m : P (PlaneOverlap.axis r) ≠ 0 := by rw [g];exact t
  refine ⟨r,fun k => P (free r k)/P (PlaneOverlap.axis r),(vector_parallel h).mpr ⟨m,fun k => ?_⟩⟩
  exact (mul_div_cancel₀ _ m).symm

omit [IsAlgClosed K] in
theorem parameter_covered (e : FieldOfDefinition →+* K) {u : Fin 2 → K} (h : u ≠ 0) :
    ∃ s z, Match e u s z ∧ ¬ avoid e s z := by
  by_cases l : OnMark (point e) (Image.atPair (point e) u)
  · obtain ⟨n,m⟩ := l
    obtain ⟨j,rfl⟩ := reordered.2 n
    obtain ⟨b,w⟩ := (mark_fiber (opens e) (point_solves e) h (ordered j)).mp m
    obtain ⟨c,g⟩ := w.scale (param_ne _ j b)
    obtain ⟨i,z,r⟩ := ray_cover (tangent_ne e j b)
    refine ⟨.over j i,z,?_,fun p => p.1 r.1⟩
    rw [g]
    exact ((end_match e r.1 j i b).mpr r).scale c
  obtain ⟨r,z,t⟩ := plane_lift (atPair_ne (opens e) (point_solves e) h)
  refine ⟨.plain r,z,t,?_⟩
  rintro ⟨n,k⟩
  exact l ⟨n,t.symm.trans (CenterMeet.chart_not_zero _ _) k⟩

omit [CharZero K] [IsAlgClosed K] in
theorem Atlas.all (h : Atlas V) (s : PatchIndex) :
    ∃ D E, LocalChart e V.equation s D E := by
  cases s with
  | plain r => exact ⟨_,_,h.plane r⟩
  | over j i =>
    rcases cases_index j with rfl|⟨r,rfl⟩
    · exact ⟨_,_,h.first i⟩
    exact ⟨_,_,h.old r i⟩
end
end EPI.Incidence.Coble.ParameterOpen
