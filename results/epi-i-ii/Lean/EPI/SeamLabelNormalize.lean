import EPI.SeamLabelShift

/-! Use the pencil lift to identify the slow section with the missing pole of the fast factorization. -/
namespace EPI.Incidence.Coble.LabelFrame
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
open EPI.Incidence.Coble.CenterMeet EPI.Incidence.Coble.Moments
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

variable {M N : Frame K} {ν : Fin 2 → K}

theorem normalized_frame [CharZero K] (h : Normalized D E U) (d : residualBase D ≠ 0)
    (t : eval z (residualBase D) = 0) (o : Ruling (point e) ν (fiberAt z U) M)
    (right : M.r = 0) : ∃ N, Framed e D E z ν N := by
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
  apply rebase_frame (M:=M) d h.equal (show Q.base = P.base from rfl) p i j t
  apply from_ruling
  · rw [show residualRows P = U from funext a]
    exact o
  have n : M.s ≠ 0 := by
    intro w
    exact M.invertible (by rw [w,right,zero_mul,zero_mul,sub_zero])
  intro u v
  change Bridge.atPair u v (fiberAt z (SlowContacts.layers Q)) = 0 ↔ M.left u v = 0
  have t₀ : SlowContacts.layers Q 0 = 1 := map_one _
  have t₁ : SlowContacts.layers Q 1 = 0 := b
  rw [SlowContacts.degree_one,t₀,t₁,map_one,map_zero,one_mul,zero_mul,add_zero,
    FastContacts.Frame.left,right,zero_mul,add_zero,mul_eq_zero_iff_left n]
end
end EPI.Incidence.Coble.LabelFrame
