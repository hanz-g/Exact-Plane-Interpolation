import EPI.MarkedSliceInverse

/-! Naturality of the coordinate graph, including maps between arbitrary split nilpotent thickenings. -/
namespace EPI.Incidence.Coble.MarkedSlice
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.FastCurve EPI.Incidence.Coble.Germ
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module
open Image Bridge EPIShared.ActualAtSitesMatrix
variable {K L : Type*} [Field K] [Field L] {A B T : Type*} [CommRing A] [CommRing B] [CommRing T]
variable {x : Point K} {e : FieldOfDefinition →+* K} {v : Ten → K × K}
variable {f p q j : R K} {m n d : ℕ} {u : Fin 2 → K} {F : H 3 K}
variable {P : Bin A} {h : A} {U : Fin 2 → A}
variable {w r g : Levels → R K} {ι : Type*} {l : ι → ℕ}
open EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
variable {π : Place T K L} {arc : Arc π} {σ : PowerSeries K →+* L} {φ : K →+* L}
variable {y : Input → PowerSeries K} {a : Div} {h₀ : K} {p₀ : K × K}
variable {v' : Ten → L × L} {f' p' j' : R L} {a' : Div}
variable {b₀ : ℕ} {c₀ : K} {c' : L} {p₁ : L × L}
variable {ρ : A →+* K} {al : K →+* A} {H : Germ.Chart} {k : Ten × Fin 2}
variable {W W' : Variables → A} {Z : Variables → K} {τ : Fin 4 ↪ Ten}
variable {b b' : Ten → A × A} {S : Columns K} {u₀ u₁ : Axes A}

variable {ρ' : B →+* K} {al' : K →+* B}

theorem Based.map (r : Based v H ρ al b) (σ : A →+* B)
    (s : ∀ x, ρ' (σ x) = ρ x) (q : ∀ y, σ (al y) = al' y) :
    Based v H ρ' al' (reduceMarks σ b) := by
  constructor
  · refine Eq.trans ?_ r.1
    exact funext fun i => Prod.ext (s _) (s _)
  intro i
  change (σ (b (H.four i)).1,σ (b (H.four i)).2) = _
  rw [r.2]
  exact Prod.ext (q _) (q _)

theorem Represents.map (r : Represents v f p H k S ρ al W u₀) (σ : A →+* B)
    (s : ∀ x, ρ' (σ x) = ρ x) (q : ∀ y, σ (al y) = al' y) :
    Represents v f p H k S ρ' al' (σ ∘ W) (u₀.map σ) := by
  have x := r.left.map σ
  have z := r.right.map σ
  have c (a : Div) (d : ℕ) (N : Complement K a d) :
      (N.map al).map σ = N.map al' := by ext i j;exact q _
  rw [c,q] at x z
  exact ⟨r.based.map σ s q,x,z,(congrArg σ r.along).trans
    (by rw [map_add,q];rfl)⟩

theorem Encodes.natural (r : Encodes v f p H k S ρ al b u₀) (σ : A →+* B)
    (s : ∀ x, ρ' (σ x) = ρ x) (q : ∀ y, σ (al y) = al' y) :
    Encodes v f p H k S ρ' al' (reduceMarks σ b) (u₀.map σ) := by
  obtain ⟨W,rfl,h⟩ := r
  exact ⟨σ ∘ W,rfl,h.map σ s q⟩

theorem Adapted.natural (h : Adapted v f p H k S) (l : Thick ρ' al')
    (r : Encodes v f p H k S ρ al b u₀) (σ : A →+* B)
    (s : ∀ x, ρ' (σ x) = ρ x) (q : ∀ y, σ (al y) = al' y)
    {z : Axes B} (t : Encodes v f p H k S ρ' al' (reduceMarks σ b) z) :
    z = u₀.map σ := t.injective (r.natural σ s q) h l

end
end EPI.Incidence.Coble.MarkedSlice
