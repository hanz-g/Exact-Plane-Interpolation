import EPI.TransverseSlice

/-! Dimension one on a frame slice, and the ten-dimensional subspace tangent to the slow incidence with fast differential an isomorphism. -/
namespace EPI.Incidence.Coble.Transverse
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module
open Image Bridge EPIShared.ActualAtSitesMatrix
variable {K L : Type*} [Field K] [Field L] {A B T : Type*} [CommRing A] [CommRing B] [CommRing T]
variable {x : Point K} {e : FieldOfDefinition →+* K} {v : Ten → K × K}
variable {f p q j : R K} {m n d : ℕ} {u : Fin 2 → K} {F : H 3 K}
variable {P : Bin A} {h : A} {U : Fin 2 → A}
variable {w r g : Levels → R K} {ι : Type*} {l : ι → ℕ}
variable {b c : Data A} {s : Data K} {t : Data L}
open EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
variable {π : Place T K L} {arc : Arc π} {σ : PowerSeries K →+* L} {φ : K →+* L}
variable {y : Input → PowerSeries K} {a : Div} {h₀ : K} {p₀ : K × K}
variable {X₀ z : Input → K} {dx : Motion K} {w₀ : Ten → D K × D K}
variable {s' : Data (D K)} {Y : Output → K}
variable {i j₀ k l₀ : Ten} {p₁ : K × K} {ℓ : R K}
variable {τ : Fin 4 ↪ Ten}
variable {v' : Ten → L × L} {f' p' : R L}


theorem MarkedResult.dimensions (a : MarkedResult π (point e) v' f' p')
    (τ : Fin 4 ↪ Ten) :
    finrank L (LinearMap.range (sliced v' f' p' τ)) = 11 ∧
    finrank L (LinearMap.ker (sliced v' f' p' τ)) = 1 := by
  have h : finrank L (LinearMap.range (sliced v' f' p' τ)) = 11 := by
    rw [LinearMap.range_eq_top.mpr (a.slice τ),finrank_top,finrank_prod,
      a.rigid.2.2.2.1,a.rigid.2.2.2.2]
  have r := (sliced v' f' p' τ).finrank_range_add_finrank_ker
  rw [h,slice_dimension] at r
  exact ⟨h,Nat.add_left_cancel (show 11 + _ = 11+1 from r)⟩

theorem MarkedResult.ten (a : MarkedResult π (point e) v' f' p')
    (τ : Fin 4 ↪ Ten) :
    ∃ g : Coker v' fast →ₗ[L] Slice L τ,
      finrank L (LinearMap.range g) = 10 ∧
      ∀ y, differential v' fast f' (g y).val = y ∧ differential v' slow p' (g y).val = 0 := by
  obtain ⟨r,t⟩ := (sliced v' f' p' τ).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (a.slice τ))
  let g := r.comp (LinearMap.inl L (Coker v' fast) (Coker v' slow))
  have l (y) : sliced v' f' p' τ (g y) = (y,0) := DFunLike.congr_fun t (y,0)
  have i : Function.Injective g := by
    intro x y k
    have d := l x
    rw [k,l] at d
    exact congrArg Prod.fst d.symm
  refine ⟨g,by rw [LinearMap.finrank_range_of_inj i,a.rigid.2.2.2.1],fun y =>
    ⟨congrArg Prod.fst (l y),congrArg Prod.snd (l y)⟩⟩

end
end EPI.Incidence.Coble.Transverse
