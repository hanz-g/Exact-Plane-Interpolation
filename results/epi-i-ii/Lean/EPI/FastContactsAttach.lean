import EPI.FastContactsEndpoints

/-! Factoring the seam quadratic gives the exact two attachment points of each bridge, including the behavior of the distinguished direction on every chart. -/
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

variable {α β γ : Label}
def parameterAt (x : Point K) (α : Label) : Fin 2 → K := ![contact x α,1]
def OnBridge (j : Fin 11) (α : Label) := α = j.castAdd 11 ∨ α = j.natAdd 11

theorem parameter_sum (o : Marked.Open x₀) (d : EPI.Incidence.value Marked.system x₀ = 0)
    (j : Fin 11) :
    parameters x₀ j = contact x₀ (j.castAdd 11) + contact x₀ (j.natAdd 11) := by
  rw [parameters,quotient,div_eq_iff (o.nonzero _),← orbit_eq d j]
  ring

theorem attachment_factor (o : Marked.Open x₀) (d : EPI.Incidence.value Marked.system x₀ = 0)
    (j : Fin 11) (ν : Fin 2 → K) :
    eval ν (conic K) - parameters x₀ j * eval ν (axis K) =
      wedge ν (parameterAt x₀ (j.castAdd 11)) * wedge ν (parameterAt x₀ (j.natAdd 11)) := by
  have k : eval ν (conic K) = ν 0 ^ 2 + 2 * ν 1 ^ 2 := by
    have p := conic_value (ν 0) (ν 1)
    rwa [Bridge.atPair,show ![ν 0,ν 1] = ν by funext i;fin_cases i <;> rfl] at p
  rw [k,axis,map_mul,eval_X,eval_X,parameter_sum o d,← orbit_eq d j]
  simp only [wedge,parameterAt,cons_val_zero,cons_val_one]
  ring

theorem Ruling.attach (p : Ruling x₀ ν q₀ M) (o : Marked.Open x₀)
    (d : EPI.Incidence.value Marked.system x₀ = 0) (j : Fin 11) :
    Hit x₀ M 1 0 j ↔ Parallel ν (parameterAt x₀ (j.castAdd 11)) ∨
      Parallel ν (parameterAt x₀ (j.natAdd 11)) := by
  rw [p.seam,← sub_eq_zero,attachment_factor o d,mul_eq_zero,parallel_pair,parallel_pair]

theorem Ruling.by_label (p : Ruling x₀ (parameterAt x₀ α) q₀ M) (o : Marked.Open x₀)
    (d : EPI.Incidence.value Marked.system x₀ = 0) (j : Fin 11) :
    Hit x₀ M 1 0 j ↔ OnBridge j α := by
  rw [p.attach o d,parallel_pair,parallel_pair]
  simp [wedge,parameterAt,sub_eq_zero,o.distinct.eq_iff,OnBridge]

end
end EPI.Incidence.Coble.FastContacts
