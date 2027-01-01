import EPI.VaryStack
import EPI.VaryOrbit

/-! First derivatives of the fixed equations along a moving marking. The auxiliary polynomials remain at their prescribed constant lift. -/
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


theorem constants_coeff (t : Constants A φ) (f : R K) :
    Coeff π f (MvPolynomial.map φ f) := by
  intro i
  rw [coeff_map]
  exact (t _).related

theorem translate_coeff (t : Coeff π f f') (h : ∀ i, Coeff π (w i) (w' i))
    (i : Levels) : Coeff π (translated f w i) (translated f' w' i) := by
  obtain ⟨F,rfl,rfl⟩ := poly_to t
  choose W k l using fun j => poly_to (h j)
  have b := poly_from π (translated F W i)
  have r : MvPolynomial.map π.special ∘ W = w := funext k
  have q : MvPolynomial.map π.generic ∘ W = w' := funext l
  rw [← Function.comp_apply (f:=MvPolynomial.map π.special),
    ← Function.comp_apply (f:=MvPolynomial.map π.generic),translated_map,translated_map,r,q] at b
  exact b

theorem rows_expansion (k : Constants A φ) (b : Coeff π j j') (t : Coeff π f f')
    (h : ∀ i, Coeff π (w i) (w' i)) (g : Levels → R K) :
    ∃ dy : Levels → R K, ∀ i, Expansion A (fixedRows j f w g i) (dy i)
      (fixedRows j' f' w' (MvPolynomial.map φ ∘ g) i) := by
  have q (i) : Coeff π (fixedRows j f w g i)
      (fixedRows j' f' w' (MvPolynomial.map φ ∘ g) i) :=
    (polynomialLink π).sub (translate_coeff t h i)
      ((polynomialLink π).mul b (constants_coeff k _))
  choose dy v using fun i => developed A (q i)
  exact ⟨dy,fun i => (v i).expand⟩

theorem moving_line {dx : Point K}
    (a : Follows A x dx x') (b : Seed x w r) (l : MovingStack π x' w r w' r')
    {dr : Levels → R K} (z : ∀ i, Expansion A (r i) (dr i) (r' i))
    {dy : Levels → R K} (k : Reading x f dy dr) :
    Response x f dy (differences x (variation x dx 0)) := by
  apply a.read k
  have g := z 0
  have h := b.plane 0
  rw [b.base] at h
  rwa [h.unique (Seam.first _),l.line] at g

end
end EPI.Incidence.Coble.Deform
