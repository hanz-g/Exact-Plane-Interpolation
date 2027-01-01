import EPIPaperICentralIncidenceBound

/-! Central spaces, their leading images and invariance under change of the jet representative. -/
namespace EPI.Incidence.Coble.TwoWeights
open EPI.Incidence.Coble.Normal FastCurve PowerSeries Module
noncomputable section
set_option autoImplicit false
universe u v w
variable {K : Type u} [Field K]
open Marked hiding X
open BiranII EPIOneMarkedRees EPI.PolynomialJet EPIShared.ActualAtSitesMatrix
open Image Bridge Smoothing Seam MarkedSlice IntegralSpecialization
variable {D : Div} {v : Ten → K × K} {b : Ten → PowerSeries K × PowerSeries K}
variable {x y g : coeffRing K} {q p a c w : ℕ}
variable {f s r : R K}
open EPIPaperI.ActualInitialWeightIdeals


attribute [local instance 2100] Field.toCommRing
open MvPolynomial hiding X C constantCoeff
variable {d n j m : ℕ}

open PlaneBlowup
variable {A : Div}

open EPI.Incidence.Coble.Germ EPI.Incidence.Coble.Cusp

namespace CentralJets
open MarkedCharts
variable {B T : Div} {z z' : TestRow A → K}

variable {H : Germ.Chart} {k : Ten × Fin 2} {M : Columns K}
  {W : Variables → PowerSeries K} {F : Coker v fast} {G : Coker v slow}


def output (X : Actual v A f) (D : Div) (s : R K)
    (z : TestRow A → K) (q p a c : ℕ) :=
  ((space X D s z q p a c a).map (tailMap f a)).comap (multiplier f s c)

theorem dim_same (X : Actual v A f) (e : classOfRow v A z = classOfRow v A z')
    (D : Div) (s : R K) (q p a c m : ℕ) :
    finrank K (space X D s z q p a c m) = finrank K (space X D s z' q p a c m) := by
  obtain ⟨j,rfl⟩ := same_class e
  exact (reindex X D s z q p a c m j).finrank_eq

theorem output_le (X : Actual v A f) (e : classOfRow v A z = classOfRow v A z')
    (D : Div) (s : R K) (q p a c : ℕ) :
    output X D s z q p a c ≤ output X D s z' q p a c := by
  obtain ⟨j,rfl⟩ := same_class e
  rintro t ⟨u,h,r⟩
  let w : space X D s z q p a c a := ⟨u,h⟩
  exact ⟨_,(reindex X D s z q p a c a j w).property,(reindex_last X D j w).trans r⟩

theorem output_same (X : Actual v A f) (e : classOfRow v A z = classOfRow v A z')
    (D : Div) (s : R K) (q p a c : ℕ) :
    output X D s z q p a c = output X D s z' q p a c :=
  le_antisymm (output_le X e _ _ _ _ _ _) (output_le X e.symm _ _ _ _ _ _)

theorem cut_read (u : CoeffCol A → PowerSeries K)
    (h : ∀ j, (PowerSeries.X : PowerSeries K)^q ∣ jetRows A b u j)
    (U : MarkedCharts v b A x q) (ex : Seam.unpack u = x)
    (t : leadingClass v A q b u = classOfRow v A z)
    (D : Div) (y : coeffRing K) (p a c : ℕ) :
    U.image D y p a c = output U.curve D (fibre K y) z q p a c ∧
    ∀ m, finrank K (U.cut D y p a c m) =
      finrank K (space U.curve D (fibre K y) z q p a c m) := by
  subst x
  let r := PowerSeries.coeff q ∘ jetRows A b u
  have e : classOfRow v A r = classOfRow v A z := t
  constructor
  · rw [← output_same U.curve e,MarkedCharts.image,cut_eq u h]
    rfl
  intro m
  rw [cut_eq u h]
  exact dim_same U.curve e D _ _ _ _ _ _

end CentralJets
end
end EPI.Incidence.Coble.TwoWeights
