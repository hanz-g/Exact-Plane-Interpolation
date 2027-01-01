import EPI.ImplicitNilpotent

/-! Coordinates for the original two marked incidences. Choose a nonzero coefficient on each section and read its value together with eight frame coordinates. -/
namespace EPI.Incidence.Coble.Germ
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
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
variable {dx : Motion K} {τ : Fin 4 ↪ Ten}
variable {v' : Ten → L × L} {f' p' : R L}

abbrev FCol := Column 68
abbrev SCol := Column 7
abbrev Variables := (Ten × Fin 2) ⊕ FCol ⊕ SCol
abbrev FRow := Row (ordersOf fast)
abbrev SRow := Row (ordersOf slow)
abbrev FixedRow := (Fin 4 × Fin 2) ⊕ Fin 2
abbrev Conditions := FRow ⊕ SRow ⊕ FixedRow

structure Chart where
  four : Fin 4 ↪ Ten
  f : FCol
  slow : SCol

def marksOf (x : Variables → A) (i : Ten) :=
  (x (.inl (i,0)),x (.inl (i,1)))

def fastOf (x : Variables → A) := Seam.unpack (n:=68) (fun k => x (.inr (.inl k)))
def slowOf (x : Variables → A) := Seam.unpack (n:=7) (fun k => x (.inr (.inr k)))

def Chart.fixed (c : Chart) : FixedRow → Variables :=
  Sum.elim (fun z => .inl (c.four z.1,z.2))
    (Fin.cases (.inr (.inl c.f)) (fun _ => .inr (.inr c.slow)))

def read (c : Chart) (x : Variables → A) : Conditions → A :=
  Sum.elim (Smoothing.tests fast (marksOf x) (fastOf x))
    (Sum.elim (Smoothing.tests slow (marksOf x) (slowOf x)) (x ∘ c.fixed))

def coordinates (v : Ten → A × A) (f p : Bin A) : Variables → A :=
  Sum.elim (fun k => markCoordinate (v k.1) k.2)
    (Sum.elim (pack 68 f) (pack 7 p))

theorem marks_coordinates (v : Ten → A × A) (f p : Bin A) :
    marksOf (coordinates v f p) = v := rfl

theorem fast_coordinates (v : Ten → A × A) (p : Bin A) (h : P.totalDegree ≤ 67) :
    fastOf (coordinates v P p) = P :=
  unpack_pack (n:=68) (.inr (Nat.lt_succ_of_le h))

theorem slow_coordinates (v : Ten → A × A) (p : Bin A) (h : P.totalDegree ≤ 6) :
    slowOf (coordinates v p P) = P :=
  unpack_pack (n:=7) (.inr (Nat.lt_succ_of_le h))

set_option maxRecDepth 4096 in
theorem read_map (ρ : A →+* B) (c : Chart) (x : Variables → A) :
    ρ ∘ read c x = read c (ρ ∘ x) := by
  funext i
  rcases i with i|i|i
  · have t := tests_map ρ fast (marksOf x) (fastOf x)
    rw [fastOf,unpack_map] at t
    exact congrFun t i
  · have t := tests_map ρ slow (marksOf x) (slowOf x)
    rw [slowOf,unpack_map] at t
    exact congrFun t i
  rfl

def equations (c : Chart) : Conditions → Implicit.Expression Variables :=
  read c (fun i => X (some i))

theorem evaluate (c : Chart) (x : Variables → A) (h : A) :
    Implicit.run (equations c) h x = read c x := by
  let ρ := Implicit.atValue h x
  change ρ ∘ read c (fun i => X (some i)) = _
  rw [read_map,show ρ ∘ (fun i => X (some i)) = x from funext (Implicit.input h x)]

theorem counts : Fintype.card Variables = 2394 ∧ Fintype.card Conditions = 2393 := by
  simp only [Variables,Conditions,FixedRow,Ten,FRow,SRow,FCol,SCol,Fintype.card_sum,Fintype.card_prod,
    Fintype.card_fin,card_column,card_row]
  decide +kernel

end
end EPI.Incidence.Coble.Germ
