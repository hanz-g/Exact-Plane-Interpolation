import EPI.SeamLocalDiskResult

/-! A single coverage statement for both members at every ordinary point and every exceptional direction. -/
namespace EPI.Incidence.Coble.LocalDisk
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.PlaneBlowup EPI.Incidence.Coble.FastSmooth
open EPI.Incidence.Coble.MarkedSlice EPI.Incidence.Coble.MarkedMeet EPI.Incidence.Coble.NodeLocal
open EPI.Incidence.Coble.FastContacts
open EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module Image Bridge EPI.Leading
variable {K L : Type*} [Field K] [Field L] {A B : Type*} [CommRing A] [CommRing B]
variable {e : FieldOfDefinition →+* K} {x₀ : Point K} {F : H 3 K} {G : H 3 L}
variable {π : Place A K L} {u z w : Fin 2 → K} {i : Fin 2} {a b t : K}
variable {p : K × K} {f g : Bin K} {d : ℕ}

variable {W R₀ G₀ : Levels → Bin K} {y : Input → PowerSeries K}
variable {q : Bin (Geometric K)} {v : Ten → Geometric K × Geometric K}
variable {j : Ten} {k : Fin 4} {r : Fin 9}

variable {S : Expansion K 11} {L₀ : Expansion K 1}
variable {g₁ f₁ : Bin (PowerSeries K)} {q₁ : Bin (Geometric K)}
variable {T : FastContacts.Family e v q}

variable {P : Fin 2 → Geometric K} {s : Bin (Geometric K)}
variable {N : SlowContacts.Atlas T s}

variable [CharZero K] [IsAlgClosed K]

def Over (C : Cover T s) (j : Ten) (i : Fin 2) (z : Fin 2 → K) :=
  (j = 0 ∧ Both (T.first i) (C.slow.first i) z) ∨
  ∃ r, j = FastCurve.indexOf r ∧ Both (T.old r i) (C.slow.old r i) z

theorem Cover.directions (C : Cover T s) (j : Ten) (u : Fin 2 → K) (n : u ≠ 0) :
    ∃ i z, Represents u i z ∧ Over C j i z := by
  obtain ⟨i,z,h⟩ := ray_cover n
  refine ⟨i,z,h,?_⟩
  rcases FastCurve.cases_index j with a | ⟨r,a⟩
  · exact .inl ⟨a,C.first i h.1⟩
  exact .inr ⟨r,a,C.old r i h.1⟩

theorem Cover.all (C : Cover T s) (R : Fin 3 → K) :
    (∃ b : PlanePatch K, Parallel R b.pt ∧ ¬ OnMark (point e) b.pt ∧
      Both (fastPlane C b) (slowPlane C b) b.coord) ∨
    ∃ j, Parallel R (planePoint (site (point e) j)) ∧
      ∀ u : Fin 2 → K, u ≠ 0 → ∃ i z, Represents u i z ∧ Over C j i z := by
  by_cases h : OnMark (point e) R
  · obtain ⟨j,k⟩ := mark_cover e R h
    exact .inr ⟨j,k,C.directions j⟩
  obtain ⟨b,r,a⟩ := plane_off R h
  exact .inl ⟨b,r,a,C.ordinary b a⟩

end
end EPI.Incidence.Coble.LocalDisk
