import EPI.SeamProjectiveOriginal

/-! Identify both original homogeneous ideals over the open charts and on their mutual overlaps. -/
namespace EPI.Incidence.Coble.ProjectiveRows
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.Moments EPI.Incidence.Coble.LabelFrame EPI.Incidence.Coble.NewtonFrame
open EPI.Incidence.Coble.SplitSections
open EPIOneMarkedRees EPI.PolynomialJet Bridge
open EPI.Incidence.Coble.FastContacts EPI.Incidence.Coble.NodeLocal EPI.Incidence.Coble.ReesChange
open EPI.Incidence.Coble.CenterMeet EPI.Incidence.Coble.LocalDisk EPI.Incidence.Coble.FastSmooth
variable {K A B : Type*} [Field K] [CommRing A] [CommRing B]
variable {e : FieldOfDefinition →+* K} {D : Expansion K 11} {E : Expansion K 1}
variable {M : Frame K} {z ν : Fin 2 → K} {x y : K}

open MvPolynomial

variable {D' : Expansion K 11} {E' : Expansion K 1} {m n : ℕ} {H : Expansion K m}
variable {ρ ξ : Bin K →+* A} {x' y' : K} {α β u t a b k : A}

theorem Active.ideals (p : Active e D E x y ρ) :
    Ideal.span {MvPolynomial.map ρ (SplitSections.fastForm D)} =
      Ideal.span {∏ i, row (matrix e D E x y ρ) (ρ (C (parameters (point e) i)))} ∧
    Ideal.span {MvPolynomial.map ρ (SplitSections.slowForm E)} =
      Ideal.span {first (matrix e D E x y ρ)} := by
  apply binary_ideals p.pair
  · rw [SplitSections.fastForm,Seam.polynomial_map]
    exact poly_hom _
  rw [SplitSections.slowForm,Seam.polynomial_map]
  exact poly_hom _

theorem Change.ideals (h : Change e D E x y ρ D' E' x' y' ξ α β)
    (p : Active e D E x y ρ) (q : Active e D' E' x' y' ξ) (l : ξ.comp C = ρ.comp C) :
    Ideal.map (substitution α β) (Ideal.span {MvPolynomial.map ξ (SplitSections.fastForm D')}) =
      Ideal.span {MvPolynomial.map ρ (SplitSections.fastForm D)} ∧
    Ideal.map (substitution α β) (Ideal.span {MvPolynomial.map ξ (SplitSections.slowForm E')}) =
      Ideal.span {MvPolynomial.map ρ (SplitSections.slowForm E)} := by
  obtain ⟨k,r,_⟩ := h
  rw [p.ideals.1,p.ideals.2,q.ideals.1,q.ideals.2]
  have w (d : K) : ξ (C d) = ρ (C d) := DFunLike.congr_fun l d
  simp only [w]
  exact ⟨product_ideal r (ρ.comp C ∘ parameters (point e)),pole_ideal r⟩
end
end EPI.Incidence.Coble.ProjectiveRows
