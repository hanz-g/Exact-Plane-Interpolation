import EPI.FastContactsLoops

/-! The actual simultaneous arc admits the labelled atlas of twenty-two formal nodes. Its strict transforms still have the unique transverse crossing. -/
namespace EPI.Incidence.Coble.FastContacts
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.PlaneBlowup EPI.Incidence.Coble.FastSmooth
open EPI.Incidence.Coble.NodeLocal
open EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module Image Bridge EPI.Leading
variable {K L : Type*} [Field K] [Field L] {A B : Type*} [CommRing A] [CommRing B]
variable {e : FieldOfDefinition →+* K} {x₀ : Point K} {F : H 3 K} {G : H 3 L}
variable {π : Place A K L} {u z w : Fin 2 → K} {i : Fin 2} {a b t : K}
variable {p : K × K} {f g : Bin K} {d : ℕ}

variable {W R₀ G₀ : Levels → Bin K} {y : Input → PowerSeries K}
variable {q : Bin (Geometric K)} {v : Ten → Geometric K × Geometric K}
variable {j : Ten} {k : Fin 4} {r : Fin 9}

open FastCurve
variable {b₀ b₁ : Bool} {Y : Fin 2 → Bin K}

variable {q₀ : Bin K} {r₀ s₀ : K} {k₀ k₁ : K} {j₀ j₁ : Fin 11}

variable {M : Frame K} {ν : Fin 2 → K}

variable {α β γ : Label} {S : Expansion K 11}

variable {T : Family e v q} {P Q : Location K}
variable {i' : Fin 2}

open MarkedMeet

structure Simultaneous (e : FieldOfDefinition →+* K) (v : Ten → Geometric K × Geometric K)
    (q s : Bin (Geometric K)) (P : Fin 2 → Geometric K)
    (T : Family e v q) : Prop extends Meeting K (point e) v q s P where
  limit : ∃ F u W G R₀, Equation (point e) F ∧ Aligned (point e) (direction u (affine F)) ∧
    Seed (point e) W R₀ ∧ Center (point e) (affine F) u W G ∧ Centers T F u W G

theorem solution_atlas [CharZero K] [IsAlgClosed K] (m : ValuedArc.Model K)
    (l : Equation (point e) F) (a : Aligned (point e) (direction u (affine F)))
    (d : Seed (point e) W R₀) (k : Center (point e) (affine F) u W G₀)
    (p : Solution (base (point e) (affine F) u W G₀) y) :
    ∃ s P T, Simultaneous e (marks (genericMap K) y) (fastForm (genericMap K) y) s P T := by
  obtain ⟨s,P,b⟩ := solution_meeting m e l a d k p
  obtain ⟨T,c⟩ := family l d a k p
  exact ⟨s,P,T,b,F,u,W,G₀,R₀,l,a,d,k,c⟩

theorem geometric_atlas [CharZero K] [IsAlgClosed K] (e : FieldOfDefinition →+* K) :
    ∃ v f s P T, Simultaneous e v f s P T := by
  obtain ⟨m⟩ := model_exists K
  obtain ⟨F,z⟩ := sextic (opens e) (point_solves e)
  obtain ⟨_,_,_,_,_,a,d,b,t,_⟩ := simultaneous e z
  exact ⟨_,_,solution_atlas m z a d b t⟩

theorem complex_atlas :
    ∃ v f s P T, Simultaneous (Marked.embed ℂ) v f s P T :=
  geometric_atlas _

end
end EPI.Incidence.Coble.FastContacts
