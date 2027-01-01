import EPI.VarySlopes

/-! A matched closed frame and a plane family on the unpaired locus produce a reading of the actual first derivative. The generic frame need not be matched. -/
namespace EPI.Incidence.Coble.Deform
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module
open Image Bridge BiranII EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
variable {K L S : Type*} [Field K] [Field L] [CommRing S] {π : Place S K L}
variable {x : Point K} {x' : Point L} {e : FieldOfDefinition →+* K}
variable {f p q j : R K} {f' p' q' j' : R L} {m n d : ℕ}

variable {a b : Rat K} {a' b' : Rat L}

variable {w r g y : Levels → R K} {w' r' g' y' : Levels → R L}
variable {A : Arc π} {φ : K →+* L} {df : R K}


theorem reading [CharZero L] (e : FieldOfDefinition →+* K)
    (k : Constants A φ) (t : ChartPair π (point e) x') (o : Marked.Open x')
    (b : pairs x' ≠ 0) (v : Coeff π f f') (u : Aligned x' f')
    (a : generated (axis K) (conic K) 11 (polynomial r)) (z : Small y)
    (s : ∀ i, (r' i).IsHomogeneous 22)
    (c : ∀ i, y' i ∈ markedIdeal (0,0) ^ 1)
    (l : ∀ i, profile x' f' r' i = atNode x' (y' i))
    {dr dy : Levels → R K}
    (p : ∀ i, Expansion A (r i) (dr i) (r' i))
    (q : ∀ i, Expansion A (y i) (dy i) (y' i)) :
    Reading (point e) f dy dr := by
  have frame := contact_of_frame o (common_regular o b) (frame_map φ a) u
  have m : Small (MvPolynomial.map φ ∘ y) := fun i => jet_map _ (z i)
  have h (i) : Coeff π (dr i) ((A.step⁻¹ • (r' - MvPolynomial.map φ ∘ r)) i) :=
    slope k (p i)
  have j (i) : Coeff π (dy i) ((A.step⁻¹ • (y' - MvPolynomial.map φ ∘ y)) i) :=
    slope k (q i)
  exact ⟨fun i => slope_hom (p i) (s i),
    fun i => jet_back (j i) (ratio_simple _ c m i),
    descend_rows e t v h j (shift_difference _ o frame m l)⟩

theorem reading_fixed [CharZero K] [CharZero L] (e : FieldOfDefinition →+* K)
    (k : Constants A φ) (t : ChartPair π (point e) x') (o : Marked.Open x')
    (b : pairs x' ≠ 0) (v : Coeff π f f') (u : Aligned x' f')
    (a : Seed (point e) w r) (z : Jets j f w g)
    (s : ∀ i, (r' i).IsHomogeneous 22)
    (c : ∀ i, w' i ∈ markedIdeal (0,0) ^ 1)
    (l : ∀ i, Planar x' i.val (w' i) (r' i))
    (h : j' ∈ markedIdeal (0,0) ^ 1) (d : atNode x' j' = 0)
    {dr dy : Levels → R K}
    (p : ∀ i, Expansion A (r i) (dr i) (r' i))
    (q : ∀ i, Expansion A (fixedRows j f w g i) (dy i) (fixedRows j' f' w' g' i)) :
    Reading (point e) f dy dr :=
  reading e k t o b v u a.bridge.generated (fun i => (z i).remainder) s
    (rows_simple c _ _ h u.order _) (fixed_restrict l d _ _) p q

end
end EPI.Incidence.Coble.Deform
