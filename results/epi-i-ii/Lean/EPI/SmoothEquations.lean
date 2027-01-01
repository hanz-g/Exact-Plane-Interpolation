import EPI.SmoothPack

/-! Old global equations are the translated coefficient jets of the sextic and the eleven positive layers. Local rows retain the displacement parameter. -/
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


variable {b c : Data A} {s : Data K} {t : Data L}


abbrev SexticRows := Row (ordersOf J)
abbrev PieceRows (i : Fin 11) := Row (ordersOf (Seam.layer (i.val+1) 0))
abbrev Old := SexticRows ⊕ (Σ i : Fin 11, PieceRows i)
abbrev Output := Old ⊕ Row Seam.sizes

def tests (a : Div) (v : Ten → A × A) (j : Bin A) (r : Row (ordersOf a)) : A :=
  (atPoint (markCoordinate (v r.1)) j).coeff (slot r.2)

def Data.old (b : Data A) : Old → A := Sum.elim
  (tests J b.sites b.sextic) (fun r => tests (Seam.layer (r.1.val+1) 0)
    b.sites (b.layers r.1.succ) r.2)

def Data.transported (b : Data A) (h : A) :=
  atPoint (markCoordinate (move h b.velocity)) ∘ b.layers

def Data.rows (b : Data A) (h : A) (i : Levels) : Bin A :=
  translated (secant h b.velocity b.sextic) (b.transported h) i +
    adjustment b.sextic (C h) b.aux i

def Data.near (b : Data A) (h : A) := extract Seam.sizes (b.rows h)

def Data.total (b : Data A) (h : A) : Output → A := Sum.elim b.old (b.near h)

theorem tests_map (ρ : A →+* B) (a : Div) (v : Ten → A × A) (j : Bin A) :
    ρ ∘ tests a v j = tests a (fun i => (ρ (v i).1,ρ (v i).2)) (MvPolynomial.map ρ j) := by
  funext r
  rw [Function.comp_apply,tests,← coeff_map,atPoint_map]
  have t := funext (coords_map ρ (v r.1))
  change ρ ∘ markCoordinate (v r.1) = _ at t
  rw [t]
  rfl

theorem old_map (ρ : A →+* B) (b : Data A) : ρ ∘ b.old = (b.map ρ).old := by
  funext r
  rcases r with r|⟨i,r⟩
  · exact congrFun (tests_map ρ J b.sites b.sextic) r
  exact congrFun (tests_map ρ (Seam.layer (i.val+1) 0) b.sites (b.layers i.succ)) r

theorem transported_map (ρ : A →+* B) (b : Data A) (h : A) :
    MvPolynomial.map ρ ∘ b.transported h = (b.map ρ).transported (ρ h) := by
  funext i
  simp [Data.transported,move_coord,atPoint_map,Data.map,Function.comp_def]

end
end EPI.Incidence.Coble.Smoothing
