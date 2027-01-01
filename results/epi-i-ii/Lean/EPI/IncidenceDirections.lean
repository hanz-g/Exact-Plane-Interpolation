import EPI.IncidencePencil
import EPI.IncidenceChecks

/-! Independence of the twelve quotient differences, directly on the unpaired incidence. The proof realizes the required dual-number velocities and proves their uniqueness in the chosen chart. -/
namespace EPI.Incidence
noncomputable section
set_option autoImplicit false
open Finset Matrix

namespace Marked

variable {K : Type*} [Field K] {x : Point K}

abbrev firstEnd (x : Point K) (i : Fin 11) := contact x (i.castAdd 11)
abbrev otherEnd (x : Point K) (i : Fin 11) := contact x (i.natAdd 11)

def motion (u : Point K) (i : Fin 11) (a y : K) :=
  targetOrbit (firstEnd u i) (otherEnd u i) a y

def targets (x : Point K) (a : K) (y : Fin 11 → K) : Point K :=
  fun j => Fin.addCases (m:=22) (n:=11) (motive:=fun _ => K) (fun _ => 0)
    (fun i => motion x i a (y i)) j

def Unpaired {K : Type*} [CommRing K] (w : Point K) :=
  ∀ i : Fin 22, value system w (i.castAdd 11) = 0

def Pencil (x u : Point K) (a : K) (y : Fin 11 → K) :=
  Unpaired (vary x u) ∧ ∀ i, QuotientStep (firstEnd (vary x u) i)
    (otherEnd (vary x u) i) a (y i)

theorem orbit_row {R : Type*} [CommRing R] (v : Point R) (i : Fin 11) :
    value system v (i.natAdd 22) =
      contact v (i.castAdd 11) * contact v (i.natAdd 11) - 2 := by
  fin_cases i <;> rfl

theorem pencil_iff (h : Open x) (u : Point K) (a : K) (y : Fin 11 → K) :
    Pencil x u a y ↔ value system (vary x u) = eps ∘ targets x a y := by
  have b (i : Fin 11) : firstEnd x i ≠ otherEnd x i := by
    intro e
    have ne : i.castAdd 11 = i.natAdd 11 := h.distinct e
    have k : i.val = 11 + i.val := congrArg Fin.val ne
    omega
  have q (i : Fin 11) :
      QuotientStep (firstEnd (vary x u) i) (otherEnd (vary x u) i) a (y i) ↔
      value system (vary x u) (i.natAdd 22) = eps (motion x i a (y i)) := by
    rw [orbit_row]
    exact quotient_step_iff (u:=firstEnd (vary x u) i) (v:=otherEnd (vary x u) i)
      (h.nonzero _) (h.nonzero _) (b i) _ _
  constructor
  · rintro ⟨p,r⟩
    funext j
    refine Fin.addCases (m:=22) (n:=11) ?_ ?_ j
    · intro i
      rw [Function.comp_apply,targets,Fin.addCases_left]
      exact p i
    intro i
    rw [Function.comp_apply,targets,Fin.addCases_right]
    exact (q i).mp (r i)
  intro p
  constructor
  · intro i
    rw [p,Function.comp_apply,targets,Fin.addCases_left]
    rfl
  intro i
  rw [q,p,Function.comp_apply,targets,Fin.addCases_right]

/-- Fixing the pencil already realizes all eleven finite differences. -/
theorem eleven (h : Open x) (s : value system x = 0) (d : IsUnit (jac x).det)
    (a : K) (y : Fin 11 → K) : ∃! u, Pencil x u a y := by
  simp_rw [pencil_iff h]
  exact prescribe s d _

/-- At [0:1] and [1:0] use the reciprocal coordinate. It has
difference εa/2. In particular the twelfth velocity is independent. -/
def Twelve (x : Point K) (b : K) (y : Fin 11 → K) (r : K × Point K) :=
  eps r.1 = (2 : D K) * eps b ∧ Pencil x r.2 r.1 y

theorem twelve (h : Open x) (s : value system x = 0) (d : IsUnit (jac x).det)
    (b : K) (y : Fin 11 → K) : ∃! r, Twelve x b y r := by
  obtain ⟨u,a,c⟩ := eleven h s d (2*b) y
  refine ⟨(2*b,u),⟨?_,a⟩,?_⟩
  · rw [scale_eps]
    rfl
  rintro ⟨q,v⟩ ⟨p,t⟩
  rw [scale_eps,scalar_eps] at p
  change q = 2*b at p
  subst q
  exact Prod.ext rfl (c v t)

theorem independent (e : FieldOfDefinition →+* K) (b : K) (y : Fin 11 → K) :
    ∃! r, Twelve (point e) b y r :=
  twelve (opens e) (point_solves e) (point_unit e) b y

end Marked

end
end EPI.Incidence
