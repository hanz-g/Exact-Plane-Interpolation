import EPI.SeamCenterMeetCompare

/-! A pencil member with correction of order two meets the normal line only at the right pole of a pencil-adapted frame. -/
namespace EPI.Incidence.Coble.CenterMeet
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
open EPI.Incidence.Coble.PlaneOverlap EPI.Incidence.Coble.Torsion
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Bridge
variable {K L : Type*} [Field K] [Field L] {A B R : Type*} [CommRing A] [CommRing B] [CommRing R]
variable {m n : ℕ} {P Q F G : Bin A} {j h a b d u v : A}
variable {σ : A →+* B} {τ : B →+* R} {x y : B}

open Image
variable {e : FieldOfDefinition →+* K} {v₀ : Ten → Geometric K × Geometric K}
variable {q s : Bin (Geometric K)} {Y : FastContacts.Family e v₀ q} {V : Cover Y s}
variable {ρ : Plane K →+* A} {k t : A} {S T : Expansion K m}

variable {i j l : Patch} {d : ℕ}

variable {z : Fin 2 → K} {a₀ b₀ : K} {g : Plane K}
variable {D : Expansion K 11} {E : Expansion K 1}

variable {D' : Expansion K 11} {E' : Expansion K 1}
variable {R₀ U : Levels → Bin K} {U' : Levels → Bin (Geometric K)}
variable {j' r' : Bin (Geometric K)}

def step (K : Type*) [Field K] := genericMap K PowerSeries.X

structure Normalized (D : Expansion K 11) (E : Expansion K 1) (U : Levels → Bin K) : Prop where
  equal : E.base = D.base
  models : ∃ j' U' r',
    Linked (standard K) (residualBase D) j' ∧
    (∀ i, Linked (standard K) (U i) (U' i)) ∧
    Linked (standard K) (0 : Bin K) r' ∧
    genericOf D = stack j' (step K) U' ∧
    genericOf E = j' + r' * C (step K)

theorem Normalized.apart (h : Normalized D E U) (d : residualBase D ≠ 0)
    (t : eval z (residualBase D) = 0) (r : SimpleRight (fiberAt z U)) : Apart D E z := by
  obtain ⟨j',U',r',⟨J,p,q⟩,l,⟨g,b,c⟩,f,s⟩ := h.models
  choose W a m using l
  let P : Expansion K 11 := ⟨J,W⟩
  let Q : Expansion K 1 := ⟨J,SlowContacts.binaryLayer 1 g⟩
  have i : genericOf P = genericOf D := by
    change MvPolynomial.map (genericMap K) (NodeLocal.assembled J W) = _
    rw [map_assembled,f,stack,show MvPolynomial.map (genericMap K) J = j' from q,
      show MvPolynomial.map (genericMap K) ∘ W = U' from funext m]
    rfl
  have j : genericOf Q = genericOf E := by
    change MvPolynomial.map (genericMap K) (NodeLocal.assembled J (SlowContacts.binaryLayer 1 g)) = _
    rw [SlowContacts.two_terms,one_mul,map_add,map_mul,map_C,s,
      show MvPolynomial.map (genericMap K) J = j' from q,
      show MvPolynomial.map (genericMap K) g = r' from c]
    rfl
  apply rebase d h.equal (show Q.base = P.base from rfl) p i j t
  apply cut_test
  · rw [show residualRows P = U from funext a]
    exact r.right
  · exact map_one _
  exact b

end
end EPI.Incidence.Coble.CenterMeet
