import EPI.SeamProductActual

/-! The two determinant opens cover the actual reduced center and carry the full products. -/
namespace EPI.Incidence.Coble.BridgeProduct
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.Moments EPI.Incidence.Coble.LabelFrame EPI.Incidence.Coble.NewtonFrame
open EPI.Incidence.Coble.SplitSections
open EPI.Incidence.Coble.ProjectiveRows
open EPIOneMarkedRees EPI.PolynomialJet Bridge
open EPI.Incidence.Coble.FastContacts EPI.Incidence.Coble.NodeLocal EPI.Incidence.Coble.ReesChange
open EPI.Incidence.Coble.CenterMeet EPI.Incidence.Coble.LocalDisk EPI.Incidence.Coble.FastSmooth
variable {K A B : Type*} [Field K] [CommRing A] [CommRing B]
variable {e : FieldOfDefinition →+* K} {D : Expansion K 11} {E : Expansion K 1}
variable {M : Frame K} {z ν : Fin 2 → K} {x y : K}

open MvPolynomial

variable {D' : Expansion K 11} {E' : Expansion K 1} {m n : ℕ} {H : Expansion K m}
variable {ρ ξ : Bin K →+* A} {x' y' : K} {α β u t a b k : A}

variable [CharZero K]

open EPI.Incidence.Coble.PlaneOverlap EPI.Incidence.Coble.Normal EPI.Incidence.Coble.FastCurve
variable {bad : (Fin 2 → K) → Prop} {v₀ : Ten → Geometric K × Geometric K}
variable {q s : Bin (Geometric K)} {Y : FastContacts.Family e v₀ q} {V : Cover Y s}
variable [IsAlgClosed K]

def coordMap (e : FieldOfDefinition →+* K) (D : Expansion K 11) (E : Expansion K 1)
    (t : Bin K) (x y : K) :=
  (algebraMap (Basic D t) (Localization.Away (baseDet e D E (basicMap D t) x y))).comp
    (basicMap D t)

def HasProduct (e : FieldOfDefinition →+* K) (D : Expansion K 11) (E : Expansion K 1)
    (x y : K) (ρ : Bin K →+* A) :=
  Nonempty (Presentation (matrix e D E x y ρ) (ρ.comp C ∘ parameters (point e))
    (MvPolynomial.map ρ (SplitSections.fastForm D)) (MvPolynomial.map ρ (SplitSections.slowForm E)))

structure Covered (e : FieldOfDefinition →+* K) (D : Expansion K 11) (E : Expansion K 1)
    (bad : (Fin 2 → K) → Prop) : Prop where
  regular : SplitSections.Basis e D E bad
  splice : Splice.Pair D E
  pieces : ∀ z, ¬ bad z → ∃ t, Avoids bad t ∧ eval z t ≠ 0 ∧
    Ideal.span {baseDet e D E (basicMap D t) 1 0,baseDet e D E (basicMap D t) 0 1} = ⊤ ∧
    ∀ x y, HasProduct e D E x y (coordMap e D E t x y)

theorem covered (l : SplitSections.Basis e D E bad) (f : Splice.Pair D E) :
    Covered e D E bad := by
  refine ⟨l,f,fun z h => ?_⟩
  obtain ⟨t,a,b⟩ := l.choose_open h
  refine ⟨t,a,b,l.cover a,fun x y => ⟨display (e:=e) (D:=D) (E:=E)
    (x:=x) (y:=y) (ρ:=coordMap e D E t x y) ⟨l.localize a x y,?_,f.same⟩⟩⟩
  rw [coordMap,RingHom.comp_apply,SplitSections.center_zero,map_zero]
end
end EPI.Incidence.Coble.BridgeProduct
