import EPIPaperIBlowupPair

/-! Cancellation of the exceptional factor only needs a non-zero-divisor. This gives a comparison even on the exceptional locus. -/
namespace EPI.Incidence.Coble.ModifiedChart
noncomputable section
set_option autoImplicit false
open EPI.Incidence.Coble.Seam EPI.Incidence.Coble.ReesChange
open EPI.Incidence.Coble.SeamFlat EPI.Incidence.Coble.SeamAffine
open EPI.Incidence.Coble.Reconstruct EPI.Incidence.Coble.Overlap
open EPI.Incidence.Coble.NodeLocal EPI.Incidence.Coble.LocalDisk
open Polynomial
variable {K : Type*} [Field K] {m : ℕ} {S : Expansion K m} {i : Face}
variable {A B : Type*} [CommRing A] [CommRing B] {x y : A}

variable {p : Plane K →+* A}

theorem ratio_regular (k : IsLeftRegular (p (scale i S))) (w : p (scale i S) ∣ p (other i S)) :
    ∃! ρ : Ambient K →+* A, baseMap ρ = p ∧ ρ (space i S) = 0 := by
  obtain ⟨t,q⟩ := w
  let l : Ambient K →+* A := Polynomial.eval₂RingHom p t
  have b : baseMap l = p := RingHom.ext fun _ => Polynomial.eval₂_C _ _
  have d : l X = t := Polynomial.eval₂_X _ _
  refine ⟨l,⟨b,by rw [equation,b,d,q]⟩,?_⟩
  rintro ψ ⟨u,h⟩
  rw [equation,u] at h
  exact Polynomial.ringHom_ext (fun j => DFunLike.congr_fun (u.trans b.symm) j)
    ((k (h.trans q)).trans d.symm)

theorem curve_regular (k : IsLeftRegular (p (scale i S))) (w : p (scale i S) ∣ p (other i S))
    (h : p (whole S) = 0) : OverMap (over S i) p := by
  obtain ⟨ρ,⟨b,e⟩,l⟩ := ratio_regular k w
  have d : ρ (divisor i S) = 0 := by
    have r := whole_factor e
    rw [b,h] at r
    exact (k.pow m) (r.symm.trans (mul_zero _).symm)
  obtain ⟨τ,t,u⟩ := (descent i S).mpr ⟨e,d⟩
  refine ⟨τ,by change baseMap (τ.comp (sectionMap S i)) = p; rw [t,b],fun φ y => u φ ?_⟩
  exact l _ ⟨(over_base φ).trans y,(in_chart φ).1⟩

theorem on_curve (a : Entire S) (i : Face) :
    IsLeftRegular (over S i (scale i S)) ∧ over S i (scale i S) ∣ over S i (other i S) ∧
      over S i (whole S) = 0 := by
  have b := (kills S i).1
  refine ⟨?_,⟨sectionMap S i X,((equation _ _ _).mp b).symm⟩,pullback (S:=S) (i:=i) (RingHom.id _)⟩
  have d := (scaled (ρ:=sectionMap S i) (S:=S) (i:=i) b).2
  have h : IsRegular (baseMap (sectionMap S i) (stepOnPlane K)) := a.regular_step i
  rw [← d] at h
  exact h.of_mul_left.left

end
end EPI.Incidence.Coble.ModifiedChart
