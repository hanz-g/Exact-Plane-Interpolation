import EPI.MarkedSliceMinors

/-! An explicit row operation detects each residual entry separately. It is the identity on columns off the pivot, so its determinant times the pivot recovers that entry. -/
namespace EPI.Incidence.Coble.MarkedSlice
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.FastCurve EPI.Incidence.Coble.Germ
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
variable {ρ : A →+* K} {al : K →+* A} {H : Germ.Chart} {k : Ten × Fin 2}
variable {W W' : Variables → A} {Z : Variables → K} {τ : Fin 4 ↪ Ten}
variable {i : CoeffCol a} {M : Complement K a d} {b : Ten → A × A}
variable {z : CoeffCol a → A} {t : Fin d → A}
variable {N : Complement A a d} {c : A}

def pad (ι : Type*) (A : Type*) [CommRing A] : (ι → A) →ₗ[A] (Option ι → A) where
  toFun x k := k.elim 0 x
  map_add' _ _ := by funext k;cases k <;>simp
  map_smul' _ _ := by funext k;cases k <;>simp

def mix (i : CoeffCol a) (j : Fin d) (A : Type*) [CommRing A] :
    (CoeffCol a ⊕ Fin d → A) →ₗ[A] (CoeffCol a → A) where
  toFun x k := if k = i then -x (.inr j) else x (.inl k)
  map_add' x y := by funext k;split <;>simp [*,add_comm]
  map_smul' c x := by funext k;split <;>simp [*]

theorem recover (l : Function.Bijective (block b i N)) (j : Fin d) :
    ∃ L : (TestRow a → A) →ₗ[A] (CoeffCol a → A),
      (∀ x, x i = 0 → L (jetRows a b x) = x) ∧
      ∀ t : Fin d → A, L (N *ᵥ t) i = t j := by
  let E := LinearEquiv.ofBijective (block b i N) l
  let L := (mix i j A).comp (E.symm.toLinearMap.comp (pad _ A))
  refine ⟨L,fun x h => ?_,fun t => ?_⟩
  · have r : E (Sum.elim x 0) = pad _ A (jetRows a b x) := by
      funext k
      cases k with
      | none => exact h
      | some k =>
        change (jetRows a b x - N *ᵥ 0) k = _
        rw [mulVec_zero,sub_zero]
        rfl
    change mix i j A (E.symm _) = x
    rw [← r,E.symm_apply_apply]
    funext k
    by_cases g : k = i
    · subst k
      simp [mix,h]
    simp [mix,g]
  have r : E (Sum.elim 0 (-t)) = pad _ A (N *ᵥ t) := by
    funext k
    cases k with
    | none => rfl
    | some k =>
      change (jetRows a b 0 - N *ᵥ (-t)) k = _
      rw [map_zero,mulVec_neg,zero_sub,neg_neg]
      rfl
  change mix i j A (E.symm _) i = _
  rw [← r,E.symm_apply_apply]
  simp [mix]

def jump (a : Div) (b : Ten → A × A) := maximal (LinearMap.toMatrix' (jetRows a b))

theorem Resolved.entries (h : Resolved b i N c z t) (l : Function.Bijective (block b i N))
    (j : Fin d) : t j ∈ jump a b := by
  obtain ⟨L,g,p⟩ := recover l j
  let D := LinearMap.toMatrix' (jetRows a b)
  let M := LinearMap.toMatrix' L * D
  have e (x) : M *ᵥ x = L (jetRows a b x) := by
    unfold M D
    rw [← mulVec_mulVec,LinearMap.toMatrix'_mulVec,LinearMap.toMatrix'_mulVec]
  have k := one_column M i z (fun x h => (e x).trans (g x h))
  rw [e,h.2,p] at k
  rw [← k]
  exact Ideal.mul_mem_left _ _ (combine D (LinearMap.toMatrix' L))

theorem Resolved.ideal (h : Resolved b i N c z t) (l : Function.Bijective (block b i N))
    (u : IsUnit c) : jump a b = Ideal.span (Set.range t) := by
  refine le_antisymm (maximal_le _ z i (h.1.symm ▸ u) ?_) (Ideal.span_le.mpr ?_)
  · rw [LinearMap.toMatrix'_mulVec,h.2]
    exact mulVec_mem (x:=t) (J:=Ideal.span (Set.range t)) (fun j => Ideal.subset_span ⟨j,rfl⟩) N
  rintro _ ⟨j,rfl⟩
  exact h.entries l j

end
end EPI.Incidence.Coble.MarkedSlice
