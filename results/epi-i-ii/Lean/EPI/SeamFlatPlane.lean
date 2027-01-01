import EPI.SeamFlatRepresent

/-! Each of the three standard plane charts has regular sample points, and all unmarked points pass the common test. -/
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

open Image
variable {e : FieldOfDefinition →+* K} {v₀ : Ten → Geometric K × Geometric K}
variable {q s : Bin (Geometric K)} {Y : FastContacts.Family e v₀ q} {V : Cover Y s}
variable {P₀ : Fin 2 → Geometric K} {y₀ : Input → PowerSeries K}
variable {W₀ : Ten → Fin 2 → PowerSeries K}
variable [CharZero K] [IsAlgClosed K]

theorem regular_at (V : Cover Y s) (j : Patch)
    (p : ¬ OnMark (point e) (vector z j)) : Both (swift V j) (gentle V j) z := by
  cases j
  · have q : markCoordinate (z 0,z 1) = z := by funext i;fin_cases i <;> rfl
    have u := V.ordinary (.front (z 0,z 1)) p
    change Both (swift V .front) (gentle V .front) (markCoordinate (z 0,z 1)) at u
    rwa [q] at u
  · exact V.ordinary (.center z) p
  exact V.ordinary (.back z) p

theorem off_sample (e : FieldOfDefinition →+* K) (j : Patch) :
    ∃ z, ¬ OnMark (point e) (vector z j) := by
  obtain ⟨b,h⟩ := (Set.finite_range fun i => (site (point e) i).1).exists_notMem
  cases j
  · refine ⟨![b,0],fun k => ?_⟩
    obtain ⟨i,t⟩ := mark_cover e _ k
    have w : b * 1 = 1 * (site (point e) i).1 := t 1 0
    rw [mul_one,one_mul] at w
    exact h ⟨i,w.symm⟩
  · refine ⟨0,fun k => ?_⟩
    obtain ⟨i,t⟩ := mark_cover e _ k
    have w : (1:K) * 1 = 0 * (site (point e) i).1 := t 1 0
    rw [mul_one,zero_mul] at w
    exact one_ne_zero w
  refine ⟨0,fun k => ?_⟩
  obtain ⟨i,t⟩ := mark_cover e _ k
  have w : (1:K) * 1 = 0 * (site (point e) i).2 := t 2 0
  rw [mul_one,zero_mul] at w
  exact one_ne_zero w
end
end EPI.Incidence.Coble.SeamFlat
