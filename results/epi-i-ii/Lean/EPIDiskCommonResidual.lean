import EPIActualDiskCodimension

/-! Paper I, Lemma 3.1. Divide once on the central blowup and test the same section twice. -/
namespace EPI.Incidence.Coble.TwoWeights.Disk
open AlgebraicGeometry CategoryTheory
open EPI.Incidence.Marked hiding X
open AlgebraicGeometry.Scheme.Modules
open ProjectiveMarks BlowCenter BlowBase Hartogs
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix
open BiranII Module IntegralSpecialization
open Bridge Seam Smoothing MarkedSlice PowerSeries
open scoped AlgebraicGeometry
noncomputable section
set_option autoImplicit false
universe u
attribute [local instance] Hartogs.over
variable {K : Type u} [Field K] {b : Ten → PowerSeries K × PowerSeries K}
variable (e : Function.Injective (centres b)) {D T A B : Div} {x y : coeffRing K} {q p a c w : ℕ}

theorem passes (d : 0 ≤ D.1)
    (X : Actual (centres b) A (fibre K x)) (Y : Actual (centres b) B (fibre K y))
    (cop : IsRelPrime (fibre K x) (fibre K y))
    (hq : 0 < q) (hp : 0 < p) (ha : 0 < a) (hc : 0 < c)
    (t : D - (a • A + c • B) = T) (wf : q*a ≤ w) (ws : p*c ≤ w)
    (zero : deficit D b x y q p a c = 0) :
    imageAt e D w ≤ simultaneous e D T x y a c hq hp := by
  have fd : Module.Finite K (Global D b w) := Module.Finite.equiv (sectionsEquiv e D w).symm
  have h := codimension e d X Y cop hq hp ha hc t wf ws
  rw [zero,Nat.add_zero] at h
  have u := Submodule.eq_of_le_of_finrank_le inf_le_left h
  exact inf_eq_left.mp u

theorem common (d : 0 ≤ D.1)
    (X : Actual (centres b) A (fibre K x)) (Y : Actual (centres b) B (fibre K y))
    (cop : IsRelPrime (fibre K x) (fibre K y))
    (hq : 0 < q) (hp : 0 < p) (ha : 0 < a) (hc : 0 < c)
    (t : D - (a • A + c • B) = T) (wf : q*a ≤ w) (ws : p*c ≤ w)
    (zero : deficit D b x y q p a c = 0) (s : Γ(strict (centres b) D,⊤)) (hs : s ∈ imageAt e D w) :
    ∃! u : Γ(strict (centres b) T,⊤),
      plane e D s = (fibre K x)^a * (fibre K y)^c * plane e T u ∧
      planeEquiv e T u ∈ jointTests D T (centres b) b x y a c hq hp := by
  obtain ⟨r,hr,g⟩ := passes e d X Y cop hq hp ha hc t wf ws zero hs
  obtain ⟨u,rfl⟩ := (planeEquiv e T).surjective r
  refine ⟨u,⟨g.symm,hr⟩,fun z h => (planeEquiv e T).injective (Subtype.ext ?_)⟩
  have k := mul_ne_zero (pow_ne_zero a X.nz) (pow_ne_zero c Y.nz)
  exact mul_left_cancel₀ k (h.1.symm.trans g.symm)

end
end EPI.Incidence.Coble.TwoWeights.Disk
