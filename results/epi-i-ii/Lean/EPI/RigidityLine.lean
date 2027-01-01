import EPI.SmoothBoth

/-! The remaining direction of the old pencil gives a nonzero class in the fixed cokernel. The incidence proof now works without normalizing either component of the pencil in advance. -/
namespace EPI.Incidence.Coble.Rigidity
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

theorem other (x : Point K) (b : K) : Planar x 0 (C b * X 1) (old x 0 b) := by
  refine ⟨mem_sections.mpr ⟨?_,fun i => ?_⟩,
    C b * X 2,(isHomogeneous_X _ _).C_mul b,by simp [affine],?_⟩
  · exact (totalDegree_mul _ _).trans (by simp [Seam.layer,systemClass])
  · by_cases r : i = 0
    · subst i
      change C b * X (1:Fin 2) ∈ markedIdeal (site x 0)^1
      rw [mem_one,first_site,map_mul,eval_X]
      exact mul_zero _
    simp [Seam.layer,systemClass,ordersOf,r]
  rw [map_mul,pull_X,show pull x (C b) = C b by simp [pull],factor_z,old,pow_zero]
  simp only [map_zero,zero_mul,zero_add,mul_one,axis]
  ring

theorem line_forced [CharZero K] (e : FieldOfDefinition →+* K)
    (a : Nodal (point e) j) (t : Aligned (point e) f) (b c : K)
    (d : w 0 = C b * X 1 + C c)
    (l : ∀ i, w i ∈ sections (site (point e)) (Seam.layer i.val 0))
    (z : Jets j f w g) : b = 0 := by
  have m := z.simple a.order.1 t.order
  have c0 : c = 0 := by
    have k := mem_one.mp (m 0)
    rw [d,map_add,map_mul,eval_X,eval_C,eval_C] at k
    change b * 0 + c = 0 at k
    simpa using k
  rw [c0,map_zero,add_zero] at d
  have q (i) : ∃ p : R K, (i = (0:Levels) → p = old (point e) 0 b) ∧ p.IsHomogeneous 22 ∧
      Planar (point e) i.val (w i) p := by
    by_cases u : i = 0
    · subst i
      rw [d]
      exact ⟨_,fun _ => rfl,old_hom _ _ _,other _ _⟩
    obtain ⟨n,k⟩ := Nat.exists_eq_succ_of_ne_zero (by simpa using u : i.val ≠ 0)
    have r := add_point (l i) (m i)
    rw [k] at r ⊢
    obtain ⟨p,r,h⟩ := represent e n r
    exact ⟨p,fun v => (u v).elim,h,r⟩
  choose r r₀ h q using q
  have y := (jet_criterion (m:=11) e a q h t).mpr ((jet_auxiliary a).mp (a.orders z))
  rw [r₀ 0 rfl] at y
  exact (fast_match e _ _).mp ⟨_,y,fun _ k => k.single y⟩

end
end EPI.Incidence.Coble.Rigidity
