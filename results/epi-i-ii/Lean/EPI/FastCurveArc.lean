import EPI.FastCurveInitial

/-! The obstruction to a proper component uses only the old double sextic family and its aligned first displacement. -/
namespace EPI.Incidence.Coble.FastCurve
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
open EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
variable {π : Place T K L} {arc : Arc π} {σ : PowerSeries K →+* L} {φ : K →+* L}
variable {y : Input → PowerSeries K} {a : Div} {h₀ : K} {p₀ : K × K}
variable {v' : Ten → L × L} {f' p' j' : R L} {a' : Div}
variable {b₀ : ℕ} {c₀ : K} {c' : L} {p₁ : L × L}
variable {S : Finset (Fin 9)} {δ : ℕ}
variable {i : Fin 9} {z : Pairs}
variable {W : Fin (m+1) → R K} {W' : Fin (m+1) → R L}
variable {b' : R L} {b₁ : R K}

variable {k : ℕ} {H₀ : H 3 K}
variable {Z : Fin (m+1) → R K} {α β : Seam.Rat K}
variable {Z' : Fin (m+1) → R L} {Q : Fin (m+1) → R K} {Q' : Fin (m+1) → R L}

structure Setup (arc : Arc π) (e : FieldOfDefinition →+* K) (F : H 3 K)
    (v' : Ten → L × L) (j' : R L) (f : R K) (f' : R L) : Prop where
  equation : Equation (point e) F
  marks : MarkedPair π (site (point e)) v'
  parameter : Related π 0 arc.step
  specializes : Coeff π (affine F) j'
  degree : j'.totalDegree ≤ 6
  origin : j' ∈ markedIdeal (0,0) ^ 2
  nodes : ∀ i, i ≠ 0 → j' ∈ markedIdeal (v' i) ^ 2
  aligned : Aligned (point e) f
  secant : Coeff π f f'
  translate : shift (v' 0) j' = j' + C arc.step * f'

theorem secant_special (t : Solution (base x j u w g) y) (k : Center x j u w g)
    (i : Function.Injective σ) :
    Coeff (seriesPlace i) (direction u j)
      (secant (σ PowerSeries.X) (generic σ y).velocity (generic σ y).sextic) := by
  have v : (decode y).map PowerSeries.constantCoeff = base x j u w g := by
    rw [decode_map,t.center,k.bound.recover]
  have r := Deform.poly_from (seriesPlace i)
    (secant PowerSeries.X (decode y).velocity (decode y).sextic)
  change Coeff (seriesPlace i) (MvPolynomial.map PowerSeries.constantCoeff _)
    (MvPolynomial.map σ _) at r
  rw [secant_map,secant_map,PowerSeries.constantCoeff_X,secant_zero] at r
  have h := congrArg Data.velocity v
  have q := congrArg Data.sextic v
  change PowerSeries.constantCoeff ∘ (decode y).velocity = u at h
  change MvPolynomial.map PowerSeries.constantCoeff (decode y).sextic = j at q
  rw [h,q] at r
  rw [generic,← decode_map]
  exact r

theorem solution_setup (t : Solution (base (point e) (affine F) u w g) y)
    (k : Center (point e) (affine F) u w g) (l : Equation (point e) F)
    (a : Aligned (point e) (direction u (affine F))) (i : Function.Injective σ) :
    Setup (seriesArc i) e F (marks σ y) (generic σ y).sextic
      (direction u (affine F)) (secant (σ PowerSeries.X) (generic σ y).velocity
        (generic σ y).sextic) := by
  have b := t.lifted k i
  obtain ⟨r,z⟩ := mem_sections.mp b.sextic
  have p := z 0
  rw [b.first] at p
  refine ⟨l,?_,b.parameter,b.special,r,p,?_,a,secant_special t k i,?_⟩
  · intro n
    by_cases j : n = 0
    · subst n
      rw [marks,Function.update_self,first_site]
      exact ⟨(t.velocity k.bound i 0).related,(t.velocity k.bound i 1).related⟩
    rw [marks,Function.update_of_ne j]
    exact b.marked n
  · intro n h
    rw [marks,Function.update_of_ne h]
    exact z n
  rw [marks,Function.update_self]
  exact b.displacement

end
end EPI.Incidence.Coble.FastCurve
