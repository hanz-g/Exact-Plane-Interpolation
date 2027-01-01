import EPIEllipticTateExpansion

/-! Finite dimensionality and the intrinsic local section of a recurring family. -/
namespace EPI.Elliptic
noncomputable section
set_option autoImplicit false
open Finset

open EPI.Incidence EPI.Incidence.Coble EPI.Incidence.Marked
open EPI.Incidence.Image EPI.Incidence.Coble.Cusp
open EPI.Incidence.Coble.Normal
variable {K : Type*} [Field K]

open EPI.Mixed Filter Topology
open EPI.Tail (r α β root_bounds)

open PowerSeries Module
variable {D : Coble.Div} {A : Powers} {z : ℚ}

variable {n o : ℕ} {l : ℕ → ℤ}
open scoped LaurentSeries
open EPI.Incidence.Coble.SmoothingWithArcs

namespace Torus
variable (s : Torus K D) {c : ℤ → ℤ → LaurentSeries K}

def Recurs (n : ℕ) (c : ℤ → ℤ → LaurentSeries K) : Prop :=
  Automorphic n (n-2*(numbers D).x) (n-(numbers D).x) (parameter K)
    (unitMap (includePS K) (s.rho n)) c

theorem finite (b : Balanced n (n-2*(numbers D).x) l) (p : 0 < n) (A : Powers) (z : ℚ) (o : ℕ) :
    FiniteDimensional (LaurentSeries K) (s.space A z n o) := by
  let U := solutions n (n-2*(numbers D).x) (n-(numbers D).x) (parameter K)
    (unitMap (includePS K) (s.rho n))
  have h : s.space A z n o ≤ U := fun _ g => g.1
  have : FiniteDimensional (LaurentSeries K) U :=
    (fourierEquiv b (N:=(n:ℤ)-(numbers D).x) (by ring) p _ _ 1).symm.finiteDimensional
  exact FiniteDimensional.of_injective _ (Submodule.inclusion_injective h)

variable [CharZero K]

def germ (n : ℕ) (c : ℤ → ℤ → LaurentSeries K) :=
  localSum (n-(numbers D).x) s.root (includePS K s.trace) c

theorem represents (b : Balanced n (n-2*(numbers D).x) l) (p : 0 < n)
    (g : s.Recurs n c) :
    Represents n (n-(numbers D).x) s.root (includePS K s.trace) c (s.germ n c) := by
  have w : unitMap (includePS K) (s.factor n) =
      unitMap (includePS K) (s.rho n) * s.root^((n:ℤ)-2*(numbers D).x) := by
    rw [← s.twist_eq,twist,div_mul_cancel]
  exact Automorphic.formal g b (by ring) p w s.trace

theorem mem (b : Balanced n (n-2*(numbers D).x) l) (p : 0 < n)
    (g : s.Recurs n c) (A : Powers) (z : ℚ) (o : ℕ) :
    c ∈ s.space A z n o ↔ FlatJet n (rows A.a z o) (fun j => coeff j (s.germ n c)) := by
  rw [← (s.represents b p g).vanish]
  exact ⟨fun h => h.2,fun h => ⟨g,h⟩⟩

end Torus

end
end EPI.Elliptic
