import EPI.SlowContactsValue

/-! Both members use the same base equations at every mark. The first-order polar identities retain their actual normalization. -/
namespace EPI.Incidence.Coble.SlowContacts
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.PlaneBlowup EPI.Incidence.Coble.FastSmooth
open EPI.Incidence.Coble.NodeLocal EPI.Incidence.Coble.FastContacts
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

open FastCurve
variable {s : Bin (Geometric K)} {b₀ b₁ : Bool} {i' : Fin 2}

variable {old moved : Ten → L × L} {j' q' s' : Bin L} {c h : L} {Z : Fin 2 → L}

variable {O : Ten → Geometric K × Geometric K} {U : Fin 2 → Geometric K}
variable {J' Q' : Bin (Geometric K)} {c' : Geometric K}

def central (L₀ : Expansion K 1) := MvPolynomial.map PowerSeries.constantCoeff L₀.base
def layers (L₀ : Expansion K 1) := MvPolynomial.map PowerSeries.constantCoeff ∘ L₀.layer

structure Atlas (T : FastContacts.Family e v q) (s : Bin (Geometric K)) where
  line : Expansion K 1
  old : Fin 9 → Fin 2 → Expansion K 1
  first : Fin 2 → Expansion K 1
  line_eq : Matches T.line 1 (lineCurve s) line
  old_eq : ∀ r i, Matches (T.old r i) 1 (oldCurve v s r i) (old r i)
  first_eq : ∀ i, Matches (T.first i) (X 0) (firstCurve v s i) (first i)
  sextic : H 3 K
  equation : Equation (point e) sextic
  origin : ∀ i, central (first i) = strict (0,0) i 2 (affine sextic)
  unit : ∀ i b z, Represents (endVector (point e) b) i z → eval z (layers (first i) 1) ≠ 0

theorem combine [CharZero K] [IsAlgClosed K]
    (a : Aligned (point e) (direction u (affine F))) (d : Centers T F u W G₀)
    (p : ValuedArc.Pencil (standard K) e F O v J' Q' c')
    (t : At (standard K) u U) (m : v 0 = move (genericMap K PowerSeries.X) U)
    (o : O 0 = (0,0)) (l : Related (standard K) 0 (genericMap K PowerSeries.X)) :
    Nonempty (Atlas T (J'+c' • (Q'*Q'))) := by
  obtain ⟨P,r⟩ := plane_slow p.equation d p.limit
  choose B h using old_slow d p.after p.limit
  choose D k using first_slow p.equation d p.after p.limit
  refine ⟨⟨P,B,D,r,h,k,F,p.equation,?_,?_⟩⟩
  · intro i
    rw [central,(k i).base]
    exact d.first_base i
  intro i b z j
  change eval z (MvPolynomial.map PowerSeries.constantCoeff ((D i).layer 1)) ≠ 0
  rw [pole p t m o l (k i) j.1]
  exact unit_direction e a j

end
end EPI.Incidence.Coble.SlowContacts
