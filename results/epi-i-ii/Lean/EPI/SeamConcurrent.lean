import EPI.SeamNine

/-! Simultaneous effectivity is reduced to lifting the regularized fast-system equations, with no fixed-nine restriction and no separate slow equations. -/
namespace EPI.Incidence.Coble.Seam
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module
variable {K : Type*} [Field K] {v : Ten → K × K} {f g j : R K}
variable {d n m r : ℕ} {e : FieldOfDefinition →+* K}
open Image


open Bridge BiranII
variable {A : Type*} [CommRing A] {P : Bin A} {B C' : Bin (Bin K)}

variable {x : Point K} {p q : Bin K} {F : H 3 K}

open EPI.Leading

variable {a b : Rat K}

variable {T : Type*} [CommRing T] {u w : Fin (m+1) → A} {c : A}

variable {W R' : Fin (m+1) → R K}

variable {w r g₀ g₁ : Levels → R K}

variable {G : Fin (m+1) → R K} {g' : Fin (m+1) → A}

variable {P₀ : K × K} {h : K}

open EPI.Incidence.Coble.Torsion
variable {L S : Type*} [Field L] [CommRing S] {π : Place S K L}
    {v' : Ten → L × L} {j' f' : R L} {P' : L × L} {h' : L}
    {W' G' : Fin (m+1) → R L}

open EPI.Incidence.Coble.Normal

structure Lifted (π : Place S K L) (x : Point K) (j : R K) (w : Levels → R K)
    (v' : Ten → L × L) (P' : L × L) (h' : L)
    (j' f' : R L) (W' G' : Levels → R L) : Prop where
  line : w 0 = X 0
  marked : MarkedPair π (site x) v'
  first : v' 0 = (0,0)
  parameter : Related π 0 h'
  special : Coeff π j j'
  sextic : j' ∈ sections v' J
  plane : ∀ i, Coeff π (w i) (W' i)
  layer_mem : ∀ i, W' i ∈ sections v' (layer i.val 0)
  displacement : shift P' j' = j' + C h' * f'
  local_eq : Family j' f' P' h' W' G'

variable {w' g'' : Levels → R L}

theorem Lifted.both [CharZero K] [IsAlgClosed K] [IsAlgClosed L]
    (t : Lifted π (point e) j w v' P' h' j' f' w' g'') (z : j ≠ 0) :
    Effective (Function.update v' 0 P') fast ∧ Effective (Function.update v' 0 P') slow :=
  ⟨fast_effective t.special t.plane t.parameter z t.line t.first t.sextic t.layer_mem t.local_eq t.displacement,
   moving_slow t.marked t.sextic (t.special.ne z) _⟩

theorem Lifted.central [CharZero K] [IsAlgClosed K] [IsAlgClosed L]
    (t : Lifted π (point e) j w v' P' h' j' f' w' g'') (z : Equation (point e) F)
    (b : affine F = j) :
    Effective (Function.update v' 0 P') fast ∧ Effective (Function.update v' 0 P') slow :=
  t.both (b ▸ (affine_sextic e z).1.nz)

end
end EPI.Incidence.Coble.Seam
