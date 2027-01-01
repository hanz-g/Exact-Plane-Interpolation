import EPI.RigidityLine

/-! A linear presentation with fixed old sites, sextic and displacement. The two scalar inputs allow the constant and the other slope of the first line to move. -/
namespace EPI.Incidence.Coble.Rigidity
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module
open Image Bridge EPIShared.ActualAtSitesMatrix
variable {K L : Type*} [Field K] [Field L] {A B T : Type*} [CommRing A] [CommRing B] [CommRing T]
variable {x : Point K} {e : FieldOfDefinition →+* K} {v : Ten → K × K}
variable {f p q j : R K} {m n d : ℕ} {u : Fin 2 → K} {F : H 3 K}
variable {P : Bin A} {h : A} {U : Fin 2 → A}
variable {w r g : Levels → R K} {ι : Type*} {l : ι → ℕ}
variable {b c : Data A} {s : Data K} {t : Data L}
open EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
variable {π : Place T K L} {arc : Arc π} {σ : PowerSeries K →+* L} {φ : K →+* L}
variable {y : Input → PowerSeries K} {a : Div} {h₀ : K} {p₀ : K × K}

abbrev Cols := Fin 2 ⊕ Row sizesW ⊕ Row trims
abbrev Pieces := Σ i : Fin 11, PieceRows i
abbrev Targets := Pieces ⊕ Row Seam.sizes

def stack (z : Cols → A) : Levels → Bin A :=
  Fin.cases (C (z (.inl 1)) * X 1 + C (z (.inl 0)))
    (inflate sizesW (fun i => z (.inr (.inl i))))

def aux (z : Cols → A) := inflate trims (fun i => z (.inr (.inr i)))

def freeze (b : Data A) (z : Cols → A) : Data A :=
  { b with layers := stack z, aux := aux z }

def system (b : Data A) (h : A) (z : Cols → A) : Targets → A :=
  Sum.elim (fun i => (freeze b z).old (.inr i)) ((freeze b z).near h)

theorem num_cols : Fintype.card Cols = 11079 := by
  rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_fin,card_row,card_row]
  decide +kernel

theorem num_targets : Fintype.card Targets = 9736 := by
  rw [Fintype.card_sum,piece_count,card_row]
  decide +kernel

theorem freeze_map (ρ : A →+* B) (b : Data A) (z : Cols → A) :
    (freeze b z).map ρ = freeze (b.map ρ) (ρ ∘ z) := by
  refine Data.ext rfl rfl rfl ?_ ?_
  · funext i
    refine Fin.cases ?_ (fun i => ?_) i <;> simp [Data.map,freeze,stack,inflate,unpack_map,Function.comp_def]
  funext i
  simp [Data.map,freeze,aux,inflate,unpack_map,Function.comp_def]

theorem system_map (ρ : A →+* B) (b : Data A) (h : A) (z : Cols → A) :
    ρ ∘ system b h z = system (b.map ρ) (ρ h) (ρ ∘ z) := by
  have t := old_map ρ (freeze b z)
  have e := near_map ρ (freeze b z) h
  rw [freeze_map] at t e
  funext i
  rcases i with i|i
  · exact congrFun t (.inr i)
  exact congrFun e i

end
end EPI.Incidence.Coble.Rigidity
