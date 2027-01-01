import EPI.ImplicitInverse

/-! The common tangent line moves at least one actual mark coordinate. Lift its velocity to the two normalized equations. -/
namespace EPI.Incidence.Coble.Germ
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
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
variable {dx : Motion K} {τ : Fin 4 ↪ Ten}
variable {v' : Ten → L × L} {f' p' : R L}
variable {Z V : Variables → K} {H : Chart}

open Deform

variable {g₀ : R K} {i : Column n} {Y : Values K a}

variable {ρ : A →+* K} {al : K →+* A} {I : Ideal A}
variable {W W' : Variables → A} {k : Ten × Fin 2}

theorem nonzero_kernel {M N : Type*} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    (D : M →ₗ[K] N) (d : finrank K (LinearMap.ker D) = 1) : ∃ z, z ≠ 0 ∧ D z = 0 := by
  by_contra! h
  have a : LinearMap.ker D = ⊥ := LinearMap.ker_eq_bot'.mpr (fun x k => by
    by_contra r
    exact h x r k)
  rw [a,finrank_bot] at d
  contradiction

theorem joint_direction (t : MarkedResult π (point e) v' f' p') (τ : Fin 4 ↪ Ten) :
    ∃ dx, dx ≠ 0 ∧ jointMap v' f' p' dx = 0 ∧ readFour L τ dx = 0 := by
  have r := t.dimensions τ
  obtain ⟨z,h,l⟩ := nonzero_kernel (sliced v' f' p' τ) r.2
  exact ⟨z.val,fun d => h (Subtype.ext d),l,z.property⟩

theorem direction (t : MarkedResult π (point e) v' f' p') (h : Good H f' p') :
    ∃ (z : Variables → L) (k : Ten × Fin 2), derivative H (coordinates v' f' p') z = 0 ∧
      z (.inl k) ≠ 0 := by
  obtain ⟨dx,q,d,k⟩ := joint_direction t H.four
  obtain ⟨r,dr,j,n⟩ := restore t.fast_mem h.1 (dx:=dx) (Y:=0)
    ((congrArg Prod.fst d).trans (map_zero _).symm) 0
  obtain ⟨s,ds,l,m⟩ := restore t.slow_actual.mem h.2 (dx:=dx) (Y:=0)
    ((congrArg Prod.snd d).trans (map_zero _).symm) 0
  have u : ∃ i j, dx i j ≠ 0 := by
    by_contra! g
    exact q (funext fun i => funext fun j => g i j)
  obtain ⟨i,b,a⟩ := u
  refine ⟨coordinates (motionSites dx) r s,(i,b),funext fun i => ?_,?_⟩
  · rcases i with i|i|i
    · rw [fast_test,marks_coordinates,fast_coordinates _ _ (mem_sections.mp t.fast_mem).1,
        fast_coordinates _ _ dr,motion_coordinates,j]
      rfl
    · rw [slow_test,marks_coordinates,slow_coordinates _ _ (mem_sections.mp t.slow_actual.mem).1,
        slow_coordinates _ _ ds,motion_coordinates,l]
      rfl
    rw [fixed_test]
    rcases i with ⟨i,z⟩|i
    · have y := congrFun (congrFun k i) z
      fin_cases z <;> exact y
    fin_cases i
    · exact n
    exact m
  fin_cases b <;> exact a

end
end EPI.Incidence.Coble.Germ
