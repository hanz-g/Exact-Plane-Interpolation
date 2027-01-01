import EPI.SlowContactsSection

/-! The two incidence graphs occur on the very same smooth transverse pair and use a common family of local base equations. -/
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

variable {D : Atlas T s}
variable [CharZero K] [IsAlgClosed K]

structure JointAtlas (e : FieldOfDefinition →+* K) (v : Ten → Geometric K × Geometric K)
    (q s : Bin (Geometric K)) (P : Fin 2 → Geometric K)
    (T : FastContacts.Family e v q) : Prop extends FastContacts.Simultaneous e v q s P T where
  slow_atlas : ∃ μ : Geometric K, μ ≠ 0 ∧ Nonempty (Atlas T (μ • s))

theorem solution_joint (m : ValuedArc.Model K)
    (l : Equation (point e) F) (a : Aligned (point e) (direction u (affine F)))
    (d : Seed (point e) W R₀) (k : Center (point e) (affine F) u W G₀)
    (p : Solution (base (point e) (affine F) u W G₀) y) :
    ∃ s P T, JointAtlas e (marks (genericMap K) y) (fastForm (genericMap K) y) s P T := by
  obtain ⟨s,P,b⟩ := MarkedMeet.solution_meeting m e l a d k p
  obtain ⟨T,t⟩ := FastContacts.family l d a k p
  obtain ⟨g,c,l'⟩ := pencil_same l a k p
  obtain ⟨μ,n,h⟩ := same_equation b.rigid.1.slow_dim b.slow_actual l'.member l'.not_zero
  refine ⟨s,P,T,⟨b,F,u,W,G₀,R₀,l,a,d,k,t⟩,μ,n,?_⟩
  rw [h]
  have r := p.lifted k (generic_inj K)
  have v : At (standard K) u (generic (genericMap K) y).velocity :=
    fun j => (p.specializes k.bound (generic_inj K)).velocity j
  exact combine a t l' v (Function.update_self ..) r.first r.parameter

theorem geometric_joint (e : FieldOfDefinition →+* K) :
    ∃ v f s P T, JointAtlas e v f s P T := by
  obtain ⟨m⟩ := model_exists K
  obtain ⟨F,z⟩ := sextic (opens e) (point_solves e)
  obtain ⟨_,_,_,_,_,a,d,b,t,_⟩ := simultaneous e z
  exact ⟨_,_,solution_joint m z a d b t⟩

theorem complex_joint :
    ∃ v f s P T, JointAtlas (Marked.embed ℂ) v f s P T :=
  geometric_joint _

theorem JointAtlas.counts {P : Fin 2 → Geometric K} (h : JointAtlas e v q s P T) :
    Nat.card (Edge T) = 22 ∧
    ∃ μ : Geometric K, μ ≠ 0 ∧ ∃ D : Atlas T (μ • s), Nat.card (Quotient (identify D)) = 2 := by
  obtain ⟨μ,r,⟨D⟩⟩ := h.slow_atlas
  exact ⟨contact_count T,μ,r,D,edge_count D⟩

end
end EPI.Incidence.Coble.SlowContacts
