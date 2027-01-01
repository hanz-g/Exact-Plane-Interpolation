import EPICentralTopCoefficients

/-! The whole incidence cost splits over the initial field. No input chart or arc is required. -/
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


variable (X : Actual v fast f) (Y : Actual v slow s) (D : Div)
  (u : TestRow fast → K) (l : TestRow slow → K)

theorem split_central (t : Adapted v f s H k M) (pr : Prime f) (sep : ¬ f ∣ s)
    (hq : 0 < q) (hp : 0 < p) (ha : 0 < a) (hc : 0 < c) :
    let U := output X D s u q p a c
    let V := output Y D f l p q c a
    let df := finrank K (space X D s u q p a c (a-1))
    let ds := finrank K (space Y D f l p q c a (c-1))
    FiniteDimensional K U ∧ FiniteDimensional K V ∧
    finrank K U + df = finrank K (space X D s u q p a c a) ∧
    finrank K V + ds = finrank K (space Y D f l p q c a c) ∧
    nullity X Y D (remainder D a c) u l q p a c =
      finrank K (both v (remainder D a c) f s U V) + (df+ds) := by
  obtain ⟨W,o,_⟩ := t.two_orders hq hp (classOfRow v fast u) (classOfRow v slow l)
  obtain ⟨Z⟩ := arc_charts t o X Y pr sep hq hp
  obtain ⟨rfl,rfl,hx,hy⟩ := specialize_equations t o
  obtain ⟨uf,df⟩ := cut_read (fstEq W) hx Z.U rfl (z:=u) o.2.2.2.2.1 D (slowOf W) p a c
  obtain ⟨vs,ds⟩ := cut_read (sndEq W) hy Z.V rfl (z:=l) o.2.2.2.2.2 D (fastOf W) q c a
  have fu := (Z.U.image_dimension D p a c Z.regular).1
  have fv := (Z.V.image_dimension D q c a Z.regular.symm).1
  have au := Z.U.split_dimension D p c Z.regular ha
  have av := Z.V.split_dimension D q a Z.regular.symm hc
  have g := system_dimension Z.U Z.V D (remainder D a c) ha hc
  rw [uf] at fu
  rw [vs] at fv
  rw [uf,df,df] at au
  rw [vs,ds,ds] at av
  rw [uf,vs,df,ds] at g
  exact ⟨fu,fv,au,av,(recover_count t o Z X Y u l rfl rfl D a c).symm.trans g⟩

end CentralJets
end
end EPI.Incidence.Coble.TwoWeights
