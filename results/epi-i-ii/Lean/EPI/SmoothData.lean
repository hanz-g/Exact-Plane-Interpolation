import EPI.SmoothSecant

/-! Plane data over any commutative ring. Packing imposes the specified finite degree cutoffs, the origin for the first old node and the normalized line. -/
namespace EPI.Incidence.Coble.Smoothing
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module
open Image Bridge EPIShared.ActualAtSitesMatrix
variable {K L : Type*} [Field K] [Field L] {A B T : Type*} [CommRing A] [CommRing B] [CommRing T]
variable {x : Point K} {e : FieldOfDefinition →+* K} {v : Ten → K × K}
variable {f p q j : R K} {m n d : ℕ} {u : Fin 2 → K} {F : H 3 K}
variable {P : Bin A} {h : A} {U : Fin 2 → A}

variable {w r g : Levels → R K} {ι : Type*} {l : ι → ℕ}


@[ext] structure Data (A : Type*) [CommRing A] where
  sites : Ten → A × A
  sextic : Bin A
  velocity : Fin 2 → A
  layers : Levels → Bin A
  aux : Levels → Bin A

structure Bounded (p : Data A) : Prop where
  origin : p.sites 0 = (0,0)
  degree : p.sextic.totalDegree ≤ 6
  line : ∃ c, p.layers 0 = X 0 + C c
  layers : ∀ i, (p.layers i).totalDegree ≤ 6*i.val+1
  aux : ∀ i, p.aux i = 0 ∨ (p.aux i).totalDegree + 2 < 1+2*i.val

def Data.map (ρ : A →+* B) (p : Data A) : Data B :=
  ⟨fun i => (ρ (p.sites i).1,ρ (p.sites i).2),MvPolynomial.map ρ p.sextic,
    ρ ∘ p.velocity,MvPolynomial.map ρ ∘ p.layers,MvPolynomial.map ρ ∘ p.aux⟩

def sizesW (i : Fin 11) := 6*(i.val+1)+2

inductive Input : Type
  | site (i : Fin 9) (k : Fin 2)
  | sextic (j : Column 7)
  | velocity (i : Fin 2)
  | constant
  | layer (j : Row sizesW)
  | auxiliary (j : Row trims)
  deriving DecidableEq, Fintype

def encode (p : Data A) : Input → A
  | .site i k => markCoordinate (p.sites i.succ) k
  | .sextic j => pack 7 p.sextic j
  | .velocity i => p.velocity i
  | .constant => (p.layers 0).coeff 0
  | .layer j => pack (sizesW j.1) (p.layers j.1.succ) j.2
  | .auxiliary j => extract trims p.aux j

def decode (a : Input → A) : Data A where
  sites := Fin.cases (0,0) (fun i => (a (.site i 0),a (.site i 1)))
  sextic := unpack (fun j => a (.sextic j))
  velocity := fun i => a (.velocity i)
  layers := Fin.cases (X 0 + C (a .constant)) (fun i =>
    unpack (fun j : Column (sizesW i) => a (.layer ⟨i,j⟩)))
  aux := inflate trims (fun j => a (.auxiliary j))

theorem coords_map (ρ : A →+* B) (p : A × A) (i : Fin 2) :
    ρ (markCoordinate p i) = markCoordinate (ρ p.1,ρ p.2) i := by
  fin_cases i <;> rfl

theorem encode_map (ρ : A →+* B) (p : Data A) :
    ρ ∘ encode p = encode (p.map ρ) := by
  funext i
  cases i <;> simp [encode,Data.map,pack,extract,coords_map,coeff_map]

end
end EPI.Incidence.Coble.Smoothing
