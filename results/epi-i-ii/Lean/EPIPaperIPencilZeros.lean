import BiranIIOrdinary
import Mathlib.Tactic.LinearCombination

/-! The only candidate zeros of a pencil occur on its determinant divisor. Each rules out at most one parameter. -/
namespace EPI.MovingZero
noncomputable section
set_option autoImplicit false
open Filter Module LinearMap
variable {K : Type*} [Field K] {X : Type*}
  {V : Type*} [AddCommGroup V] [Module K V]
  {W : Type*} [AddCommGroup W] [Module K W]

theorem single {v w : V} {t s : K} (h : v ≠ 0 ∨ w ≠ 0)
    (ht : v + t • w = 0) (hs : v + s • w = 0) : t = s := by
  have hw : w ≠ 0 := by
    rintro rfl
    simp only [smul_zero,add_zero] at ht
    simp [ht] at h
  have g : (t-s) • w = 0 := by
    rw [sub_smul,sub_eq_zero]
    exact add_left_cancel (ht.trans hs.symm)
  exact sub_eq_zero.mp ((smul_eq_zero.mp g).resolve_right hw)

theorem avoid_one {v w : V} (h : v ≠ 0 ∨ w ≠ 0) :
    ∀ᶠ t : K in cofinite, v + t • w ≠ 0 := by
  rw [eventually_cofinite]
  simp only [not_not]
  exact Set.Subsingleton.finite fun _ ht _ hs => single h ht hs

def wedge (v w : K × K) := v.1 * w.2 - v.2 * w.1

theorem wedge_of_zero {v w : K × K} {t : K} (h : v + t • w = 0) :
    wedge v w = 0 := by
  have e := eq_neg_of_add_eq_zero_left h
  rw [e]
  simp only [wedge,Prod.fst_neg,Prod.snd_neg,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

def Nowhere (E : X → V →ₗ[K] K × K) (v : V) : Prop := ∀ x, E x v ≠ 0

theorem count_pencil {E : X → V →ₗ[K] K × K} {v w : V} (S : Finset X)
    (base : ∀ x, E x v ≠ 0 ∨ E x w ≠ 0)
    (zeros : ∀ x, wedge (E x v) (E x w) = 0 → x ∈ S) :
    ∃ B : Finset K, B.card ≤ S.card ∧ ∀ t ∉ B, Nowhere E (v+t • w) := by
  classical
  have sel (x : X) : ∃ b : K, ∀ t : K, E x v + t • E x w = 0 → b = t := by
    by_cases h : ∃ b : K, E x v + b • E x w = 0
    · obtain ⟨b,e⟩ := h
      exact ⟨b,fun _ ht => single (base x) e ht⟩
    exact ⟨0,fun t ht => (h ⟨t,ht⟩).elim⟩
  choose b hb using sel
  refine ⟨S.image b,Finset.card_image_le,?_⟩
  intro t ht x e
  rw [map_add,map_smul] at e
  exact ht (Finset.mem_image.mpr ⟨x,zeros x (wedge_of_zero e),hb x t e⟩)

theorem pencil {E : X → V →ₗ[K] K × K} {v w : V}
    (base : ∀ x, E x v ≠ 0 ∨ E x w ≠ 0)
    (det : {x | wedge (E x v) (E x w) = 0}.Finite) :
    ∀ᶠ t : K in cofinite, Nowhere E (v+t • w) := by
  classical
  obtain ⟨B,_,hb⟩ := count_pencil det.toFinset base (fun x hx => det.mem_toFinset.mpr hx)
  exact eventually_cofinite.mpr (B.finite_toSet.subset fun t h => by
    by_contra e
    exact h (hb t e))

end
end EPI.MovingZero
