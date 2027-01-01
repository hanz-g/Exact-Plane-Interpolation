import EPIActualDiskCodimension
import EPIPaperICommonFiniteDivide

/-! The finite order comparison, including the bound on the loss inside the image and unique division on its intersection. -/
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

open CentralJets Cusp Germ MarkedCharts


variable {v : Ten → K × K} {W : Variables → PowerSeries K} {f s : Bin K}
  {r : TestRow fast → K} {l : TestRow slow → K}

open EPI.Incidence.Coble.SmoothingWithArcs
open EPI.Incidence.Coble.Transverse EPI.Incidence.Coble.Normal
variable {H : Germ.Chart} {k : Ten × Fin 2} {J : Columns K}
variable {U : Coker v fast} {V : Coker v slow}

open EPI.ActualNormalConnecting
open BinaryFrame (OnDivisor Wspace LineFrame target obey along)
attribute [local instance] overClosed


variable (i : Function.Injective v)


/-- Number of sections on the thickening with base K[t]/(t^(w+1)). -/
def levelDim (D : Div) (b : Ten → PowerSeries K × PowerSeries K) (w : ℕ) :=
  finrank K (Global D b w)

theorem increment_dim (w : ℕ) (D : Div) :
    finrank K (imageAt e D (w+1)) = levelDim D b (w+1) - levelDim D b w :=
  (consecutive e D w).2.2.1

theorem increments (D : Div) (hw : 0 < w) : finrank K (imageAt e D w) =
    levelDim D b w - levelDim D b (w-1) := by
  cases w with
  | zero => exact (Nat.lt_irrefl _ hw).elim
  | succ n => exact increment_dim e n D

theorem full_of_rank {P : Submodule K Γ(strict v T,⊤)}
    (h : finrank K (imageAt e D w) ≤
      finrank K (imageAt e D w ⊓ restored e i D T f s a c P : Submodule K _)) :
    imageAt e D w ≤ restored e i D T f s a c P := by
  have : Module.Finite K Γ(strict (centres b) D,⊤) := Module.Finite.equiv (planeEquiv e D).symm
  exact inf_eq_left.mp (Submodule.eq_of_le_of_finrank_le inf_le_left h)

structure FiniteComparison (e : Function.Injective (centres b)) (i : Function.Injective v)
    (D T : Div) (f s : Bin K) (a c w : ℕ) (P : Submodule K Γ(strict v T,⊤)) (d₁ d₂ : ℕ) :
    Prop where
  codim : finrank K (imageAt e D w) ≤
    finrank K (imageAt e D w ⊓ restored e i D T f s a c P : Submodule K _) + (d₁ + d₂)
  generic : genericDim (ordersOf D) (D.1.toNat+1) ≤ finrank K (imageAt e D w)
  successive : finrank K (imageAt e D w) =
    levelDim D b w - levelDim D b (w-1)
  estimate : finrank K (imageAt e D w) ≤ finrank K P + (d₁ + d₂)
  part : ∃! J : ↥(imageAt e D w ⊓ restored e i D T f s a c P : Submodule K _) →ₗ[K] P,
    Function.Injective J ∧
      ∀ x, plane e D x.val = f^a * s^c * (planeEquiv i T (J x).val).val
  divides : d₁ = 0 → d₂ = 0 → ∃! J : imageAt e D w →ₗ[K] P, Function.Injective J ∧
    ∀ x, plane e D x.val = f^a * s^c * (planeEquiv i T (J x).val).val

theorem compare_from_codim (hf : f ≠ 0) (hs : s ≠ 0) (hw : 0 < w)
    {P : Submodule K Γ(strict v T,⊤)} {d₁ d₂ : ℕ}
    (h : finrank K (imageAt e D w) ≤
      finrank K (imageAt e D w ⊓ restored e i D T f s a c P : Submodule K _) + (d₁ + d₂)) :
    FiniteComparison e i D T f s a c w P d₁ d₂ := by
  have g := increments e D hw
  refine ⟨h,(bounds e D w).1,g,
    h.trans (Nat.add_le_add_right (restored_rank e i D T f s a c w P) _),
    unique_division e i hf hs inf_le_right,?_⟩
  intro x y
  rw [x,y,zero_add,add_zero] at h
  exact unique_division e i hf hs (full_of_rank e i h)

end
end EPI.Incidence.Coble.TwoWeights.Disk
