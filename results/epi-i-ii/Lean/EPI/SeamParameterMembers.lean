import EPI.SeamParameterWindow

/-! Restrict the cover to the given family rather than arbitrary copies of its chart equations. -/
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

inductive Member (V : LocalDisk.Cover Y f) : PatchIndex → Expansion K 11 → Expansion K 1 → Prop
  | plain (r : Patch) : Member V (.plain r) (swift V r) (gentle V r)
  | first (i : Fin 2) : Member V (.over 0 i) (Y.first i) (V.slow.first i)
  | old (r : Fin 9) (i : Fin 2) : Member V (.over (indexOf r) i) (Y.old r i) (V.slow.old r i)

omit [CharZero K] [IsAlgClosed K] in
theorem actual (V : LocalDisk.Cover Y f) (s : PatchIndex) : ∃ D E, Member V s D E := by
  cases s with
  | plain r => exact ⟨_,_,.plain r⟩
  | over j i =>
    rcases cases_index j with rfl|⟨r,rfl⟩
    · exact ⟨_,_,.first i⟩
    exact ⟨_,_,.old r i⟩

omit [CharZero K] [IsAlgClosed K] in
theorem Member.chart (m : Member V s D E) (b : Atlas V) : LocalChart e V.equation s D E := by
  cases m with
  | plain r => exact b.plane r
  | first i => exact b.first i
  | old r i => exact b.old r i

abbrev Selected (V : LocalDisk.Cover Y f) :=
  {U : Window e V.equation // Member V U.index U.fast U.slow}

def generator (V : LocalDisk.Cover Y f) (Q : Quartics (point e)) (i : Fin 2) (U : Selected V) :=
  principal (U.val.piece Q i)

omit [IsAlgClosed K] in
theorem reaches (b : Atlas V) (Q : Quartics (point e)) (i : Fin 2) (a : K) :
    ∃ U : Selected V, (generator V Q i U).eval a ≠ 0 := by
  obtain ⟨s,z,m,l⟩ := parameter_covered e (ray_ne i a)
  obtain ⟨D,E,p⟩ := actual V s
  have q := p.chart b
  obtain ⟨t,v,h⟩ := q.bridges.regular.choose_open l
  exact ⟨⟨⟨s,D,E,q,t,v⟩,p⟩,Window.through (a:=a) (i:=i) ⟨s,D,E,q,t,v⟩ Q h m⟩
end
end EPI.Incidence.Coble.ParameterOpen
