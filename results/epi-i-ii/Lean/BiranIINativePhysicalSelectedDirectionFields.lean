import BiranIINativeSelectedMarkedDirectionCorner

namespace BiranII.NativePhysicalSelectedDirectionFields
open BiranII BiranII.NativeSelectedMarkedDirectionCorner BiranII.NativeTopJetTraceMotion
open Module LinearMap
open scoped BigOperators
set_option autoImplicit false
noncomputable section
universe u v w z
variable {k : Type u} [Field k] [CharZero k]
variable {ι : Type v} [Fintype ι] [DecidableEq ι] {J : ι → Type w}
variable {V : Type z} [AddCommGroup V] [Module k V]
/-! Transport the exact already-selected old-map corner and marked
lower/upper jet dimensions into original Sigma directions, keeping
the fixed actual restriction arrow r and count HOld. This is the
small numeric continuation of the original physical family. -/
theorem actual_physical_selected_direction_fields
    (F : ∀ i, Finset (J i)) (n : ∀ i, J i → ℕ) (d : ι → ℕ)
    (P₀ P : ∀ i,J i → k × k) (hInj : ∀ i,Function.Injective (P i))
    (r : ∀ i,V →ₗ[k] Layer k (d i)) (HOld : Finset ι → ℤ)
    (hCount : ∀ T,outerCount r T = HOld T)
    (hCodim : ∀ i,codim (range (selectedMovedTrace F n P d i)) =
      codim (range (selectedMovedTrace F n P₀ d i)))
    (hNums : ∀ i,
      finrank k (ker (atSites (fun a : F i => n i a.val) (fun a : F i => P i a.val) (d i))) =
        finrank k (ker (atSites (fun a : F i => n i a.val) (fun a : F i => P₀ i a.val) (d i))) ∧
      finrank k (Targets k (fun a : F i => n i a.val) ⧸
        range (atSites (fun a : F i => n i a.val) (fun a : F i => P i a.val) (d i+1))) =
      finrank k (Targets k (fun a : F i => n i a.val) ⧸
        range (atSites (fun a : F i => n i a.val) (fun a : F i => P₀ i a.val) (d i+1))))
    (hBest : bestCorner HOld
      (fun i => (codim (range (selectedMovedTrace F n P₀ d i)) : ℤ))
      Finset.univ ∅
      (finrank k (accepted r (fun i => range (selectedMovedTrace F n P d i)) Finset.univ) : ℤ)) :
    let dir := nativeSigmaDirectionsFromPairs P
    let coords (i : ι) : J i → k × k := fun a => (dir ⟨i,a⟩ 0,dir ⟨i,a⟩ 1)
    let c₀ (i : ι) := codim (range (selectedMovedTrace F n P₀ d i))
    (∀ i,Pairwise (fun a b : J i => dir ⟨i,a⟩ ≠ dir ⟨i,b⟩)) ∧
    (outerCount r = HOld) ∧
    (∀ i,codim (range (selectedMovedTrace F n coords d i)) = c₀ i) ∧
    bestCorner (outerCount r) (fun i => (c₀ i : ℤ)) Finset.univ ∅
      (finrank k (accepted r (fun i => range (selectedMovedTrace F n coords d i)) Finset.univ) : ℤ) ∧
    (∀ i,
      finrank k (ker (atSites (fun a : F i => n i a.val) (fun a : F i => coords i a.val) (d i))) =
        finrank k (ker (atSites (fun a : F i => n i a.val) (fun a : F i => P₀ i a.val) (d i))) ∧
      finrank k (Targets k (fun a : F i => n i a.val) ⧸
        range (atSites (fun a : F i => n i a.val) (fun a : F i => coords i a.val) (d i+1))) =
      finrank k (Targets k (fun a : F i => n i a.val) ⧸
        range (atSites (fun a : F i => n i a.val) (fun a : F i => P₀ i a.val) (d i+1)))) := by
  intro dir coords c₀
  have hCoord : coords = P := by
    funext i a
    exact actual_native_sigma_direction_pair P i a
  have hc : outerCount r = HOld := funext hCount
  refine ⟨actual_native_sigma_direction_pairwise P hInj,hc,?_,?_,?_⟩
  · rw [hCoord]
    exact hCodim
  · rw [hc,hCoord]
    exact hBest
  · rw [hCoord]
    exact hNums
end
end BiranII.NativePhysicalSelectedDirectionFields
