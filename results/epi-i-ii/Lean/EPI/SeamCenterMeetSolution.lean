import EPI.SeamCenterMeetClassified

/-! Carry the original solution, the order-two pencil correction and the simultaneous atlas through the classification. -/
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

variable {f g₀ : Bin K} {p : K × K} {r i₀ : Fin 2}

open FastCurve
variable {y₀ : Input → PowerSeries K} {P₀ : Fin 2 → Geometric K}
variable {F₀ : H 3 K} {O : Ten → Geometric K × Geometric K}
variable {X₀ : Fin 2 → Geometric K} {u₀ : Fin 2 → K}
variable {q₀ : Bin (Geometric K)} {c : Geometric K}

variable {J₀ : Ten} {r₀ : Fin 9}

variable {π : A →+* K} {α : K →+* A} {φ : PowerSeries K →+* A}
open EPI.Leading
variable {W₀ : Ten → Fin 2 → PowerSeries K}
variable {G₀ : Levels → Bin K}
variable [CharZero K] [IsAlgClosed K]

variable {u : Fin 2 → K} {F : H 3 K} {W : Levels → Bin K} {y : Input → PowerSeries K}

set_option maxRecDepth 6500 in
theorem solution_classified (m : ValuedArc.Model K)
    (l : Equation (point e) F) (a : Aligned (point e) (direction u (affine F)))
    (d : Seed (point e) W R₀) (k : Center (point e) (affine F) u W G₀)
    (p : Solution (base (point e) (affine F) u W G₀) y) :
    ∃ s P T, LocalModel e (marks (genericMap K) y) (fastForm (genericMap K) y) s P T ∧
      ∃ μ : Geometric K, μ ≠ 0 ∧ ∃ V : Cover T (μ • s), ∃ A, Classified V P y A := by
  obtain ⟨s,P,b⟩ := MarkedMeet.solution_meeting m e l a d k p
  obtain ⟨T,t⟩ := FastContacts.family l d a k p
  obtain ⟨g,c,l'⟩ := SlowContacts.pencil_same l a k p
  obtain ⟨μ,n,h⟩ := SlowContacts.same_equation b.rigid.1.slow_dim b.slow_actual l'.member l'.not_zero
  have r := p.lifted k (generic_inj K)
  have v : At (standard K) u (generic (genericMap K) y).velocity :=
    fun j => (p.specializes k.bound (generic_inj K)).velocity j
  obtain ⟨N⟩ := SlowContacts.combine a t l' v (Function.update_self ..) r.first r.parameter
  obtain ⟨E⟩ := extensions l k p l'.limit
  have j : Simultaneous e _ _ s P T := ⟨b,F,u,W,G₀,R₀,l,a,d,k,t⟩
  have H : LocalModel e _ _ s P T := by
    refine ⟨⟨j,μ,n,?_⟩,μ,n,?_⟩
    · rw [h]
      exact ⟨N⟩
    rw [h]
    exact ⟨⟨N,F,u,W,R₀,G₀,l,a,d,k,t,E,fast_regular j⟩⟩
  have b₀ : ∃ V : Cover T (μ • s), Origins V y := by
    rw [h]
    refine ⟨⟨N,F,u,W,R₀,G₀,l,a,d,k,t,E,fast_regular j⟩,rfl,rfl,p,?_⟩
    exact small_offset l' v (Function.update_self ..) r.first r.parameter
  obtain ⟨V,z⟩ := b₀
  exact ⟨s,P,T,H,μ,n,V,classify H μ z⟩
end
end EPI.Incidence.Coble.CenterMeet
