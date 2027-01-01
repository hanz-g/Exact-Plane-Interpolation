import EPI.SeamNodeLocalThickness

/-! Integral equations for an actual strict member on the original geometric arc. A single power-series polynomial in each position controls every Artin specialization. -/
namespace EPI.Incidence.Coble.NodeLocal
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.PlaneBlowup EPI.Incidence.Coble.FastSmooth
open EPI.Incidence.Coble.MarkedSlice EPI.Incidence.Coble.MarkedMeet
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module Image Bridge
open EPI.Incidence.Implicit
variable {K L : Type*} [Field K] [Field L] {A B : Type*} [CommRing A] [CommRing B]
variable {ρ : A →+* K} {al : K →+* A}
variable {x y : Fin 2 → A} {z w : Fin 2 → K}
variable {F G : Bin A} {f g : Bin K} {a b c d : A} {I : Ideal A}

variable {n : ℕ} {σ ψ : PowerSeries K →+* A} {h : A}

variable {m : ℕ} {J : Bin (PowerSeries K)} {D : Fin (m+1) → Bin (PowerSeries K)}

open EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
variable {F₁ F₂ : Bin (Geometric K)} {U : Fin (m+1) → Bin K}
variable {V : Fin (m+1) → Bin (Geometric K)}

def assembled (J : Bin (PowerSeries K)) (D : Fin (m+1) → Bin (PowerSeries K)) :=
  atPair J (C PowerSeries.X) (Seam.polynomial D)

theorem map_assembled (σ : PowerSeries K →+* A) :
    MvPolynomial.map σ (assembled J D) = atPair (MvPolynomial.map σ J)
      (C (σ PowerSeries.X)) (Seam.polynomial (MvPolynomial.map σ ∘ D)) := by
  simp only [assembled,eval_poly,map_sum,map_mul,map_pow,map_C,Function.comp_apply]

structure Expansion (K : Type*) [Field K] (m : ℕ) where
  base : Bin (PowerSeries K)
  layer : Fin (m+1) → Bin (PowerSeries K)

def Realizes (t : Expansion K m) (f : Bin K) (U : Fin (m+1) → Bin K) (g : Bin (Geometric K)) :=
  MvPolynomial.map PowerSeries.constantCoeff t.base = f ∧
  (∀ i, MvPolynomial.map PowerSeries.constantCoeff (t.layer i) = U i) ∧
  MvPolynomial.map (genericMap K) (assembled t.base t.layer) = g

theorem realize_stack (l : Linked (standard K) f F₁) (b : ∀ i, Linked (standard K) (U i) (V i))
    (w : F₂ = stack F₁ (genericMap K PowerSeries.X) V) :
    ∃ t, Realizes t f U F₂ := by
  obtain ⟨J,p,q⟩ := l
  choose d h k using b
  refine ⟨⟨J,d⟩,p,h,?_⟩
  change MvPolynomial.map (genericMap K) (assembled J d) = _
  rw [map_assembled,w,stack,show MvPolynomial.map (genericMap K) J = F₁ from q,
    show MvPolynomial.map (genericMap K) ∘ d = V from funext k]

variable {t : Expansion K m}

theorem Realizes.contact (b : Realizes t f U F₁) (l : Contact z f (U 0)) :
    AtContact PowerSeries.constantCoeff z t.base t.layer := by
  rw [AtContact,b.1,b.2.1]
  exact l

end
end EPI.Incidence.Coble.NodeLocal
