import EPI.SeamParameterSource

/-! Every parameter in either standard chart lies on an explicit principal open with an inverse. -/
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

structure Window (e : FieldOfDefinition →+* K) (F : H 3 K) where
  index : PatchIndex
  fast : Expansion K 11
  slow : Expansion K 1
  chart : LocalChart e F index fast slow
  mask : H 2 K
  admissible : Avoids (avoid e index) mask

variable {U : Window e F}

def Window.piece (U : Window e F) (Q : Quartics (point e)) (i : Fin 2) :=
  patch U.fast Q U.index U.mask i

omit [CharZero K] [IsAlgClosed K] in
theorem Window.iso (U : Window e F) (Q : Quartics (point e)) (i : Fin 2) :
    Nonempty (Identification (U.piece Q i)) := (U.chart.charts Q _ U.admissible).2 i

omit [IsAlgClosed K] in
theorem Window.through (U : Window e F) (Q : Quartics (point e)) (h : eval z U.mask ≠ 0)
    (m : Match e (PlaneBlowup.ray i a) U.index z) :
    (principal (U.piece Q i)).eval a ≠ 0 := by
  obtain ⟨d,v⟩ := (fractions e _ (ray_ne _ _) _).mp m
  apply rational_point (z:=z) h
  · change (slope K i _).eval a ≠ 0
    rwa [slope_value]
  intro k
  change (slope K i _).eval a = (slope K i _).eval a * z k
  rw [slope_value,slope_value]
  exact v k

omit [IsAlgClosed K] in
theorem Atlas.through (b : Atlas V) (Q : Quartics (point e)) (i : Fin 2) (a : K) :
    ∃ U : Window e V.equation, (principal (U.piece Q i)).eval a ≠ 0 := by
  obtain ⟨s,z,m,l⟩ := parameter_covered e (ray_ne i a)
  obtain ⟨D,E,q⟩ := b.all s
  obtain ⟨t,v,h⟩ := q.bridges.regular.choose_open l
  exact ⟨⟨s,D,E,q,t,v⟩,Window.through (a:=a) (i:=i) ⟨s,D,E,q,t,v⟩ Q h m⟩
end
end EPI.Incidence.Coble.ParameterOpen
