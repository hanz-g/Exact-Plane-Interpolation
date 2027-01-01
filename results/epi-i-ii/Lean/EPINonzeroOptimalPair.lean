import EPIUniversalCentralRows

/-! Impose nonzero leading obstruction in each block on the simultaneous minimal locus. -/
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

open EPI.Incidence.Coble.Cusp

namespace CentralJets
open MarkedCharts
variable {B T : Div} {z z' : TestRow A → K}

open EPI.CobleVeryGeneralCountableAvoidance

open EPI.VaryingRows (Regular)

theorem class_open (h : 0 < finrank K (Coker v A)) {j : TestRow A → Variables₂}
    (hj : Function.Injective j) :
    ∃ P : MvPolynomial Variables₂ K, P ≠ 0 ∧
      ∀ x, eval x P ≠ 0 → classOfRow v A (x ∘ j) ≠ 0 := by
  let _ := finrank_pos_iff.mp h
  obtain ⟨w,hw⟩ := exists_ne (0 : Coker v A)
  obtain ⟨L,t⟩ := Module.Projective.exists_dual_ne_zero K hw
  obtain ⟨z,r⟩ := (show Function.Surjective (classOfRow v A) from Submodule.mkQ_surjective _) w
  obtain ⟨y,hy⟩ := hj.surjective_comp_right z
  have e : Regular (fun x : Variables₂ → K => x ∘ j) :=
    Regular.pi fun i => Regular.variableAt (j i)
  obtain ⟨P,g⟩ := ((e.linear (classOfRow v A)).linear L).apply
  refine ⟨P,?_,fun x hx h0 => hx ?_⟩
  · intro p
    apply t
    rw [← r,← hy,← g,p,map_zero]
  · rw [g,h0,map_zero]

theorem optimal_nonzero [Uncountable K] (f s : Bin K)
    (h : 0 < finrank K (Coker v fast)) (k : 0 < finrank K (Coker v slow)) :
    ∃ u l, Optimal v f s u l ∧ classOfRow v fast u ≠ 0 ∧ classOfRow v slow l ≠ 0 := by
  obtain ⟨P,p,r⟩ := class_open h (j:=Sum.inl) Sum.inl_injective
  obtain ⟨Q,q,t⟩ := class_open k (j:=Sum.inr) Sum.inr_injective
  obtain ⟨x,u,g⟩ := optimal_avoiding v f s (fun _ : Unit => P*Q) (fun _ => mul_ne_zero p q)
  have b := g ()
  rw [map_mul] at b
  exact ⟨_,_,u,r x (left_ne_zero_of_mul b),t x (right_ne_zero_of_mul b)⟩

end CentralJets
end
end EPI.Incidence.Coble.TwoWeights
