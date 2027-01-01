import EPI.ConicHigher
import EPI.ConicCritical

/-! Assemble the only singular row and all regular rows as one vector
family in the original graded quotient. -/
namespace EPI.Quartet.Conic
open EPIOneMarkedRees EPI.PolynomialJet EPI.PlaneLine BiranII
open MvPolynomial Module
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {a b c d : K × K} {m : ℕ} {f g : R K} {p q u v : R K}
open EPI.Leading


open Filter EPI.Polar EPI.Matching
variable {r : K}

variable {x y z : K}

variable {s : K} {j : ℕ}

variable {v : Diagram}

variable {o : Cluster K} {e : ℕ}

open EPI.Collision LinearMap

theorem familyPi {I : Type*} [Fintype I] [DecidableEq I] {W : I → Type*}
    [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)]
    (f : K → ∀ i, W i) (h : ∀ i, ∃ g : K → W i,
      Family g ∧ ∀ᶠ t in cofinite, f t i = g t) :
    ∃ g : K → ∀ i, W i, Family g ∧ ∀ᶠ t in cofinite, f t = g t := by
  choose g a b using h
  refine ⟨fun t i => g i t,?_,?_⟩
  · have e := Family.sum (x:=fun t i => (single K W i) (g i t)) Finset.univ
      (fun i => (a i).map (single K W i))
    simp only [single_apply] at e
    have z (t : K) : (∑ i, Pi.single (M:=W) i (g i t)) = (fun i => g i t) :=
      Finset.univ_sum_single (fun i => g i t)
    simp_rw [z] at e
    exact e
  · filter_upwards [eventually_all.mpr b] with t ht
    exact funext ht

namespace Model
variable (w : Model o s)
variable {W : Type*} [AddCommGroup W] [Module K W]
  (F : ∀ j, W →ₗ[K] Layer K j)

def atLabel (o : Cluster K) : Row o.jets o.label.val →ₗ[K] Rows o.jets o.v.cutoff :=
  single K (fun i : Fin o.v.cutoff => Row o.jets i.val) o.label

theorem fill (x : W) (l : ∀ k, form K k (F k x) ∈ o.allowed k)
    (v u : K → Row o.jets o.label.val) (e : Family u)
    (h : ∀ᶠ t in cofinite, (w.motion t).drift F x o.label = v t + u t) :
    ∃ r : K → Rows o.jets o.v.cutoff, Family r ∧
      ∀ᶠ t in cofinite, (w.motion t).drift F x = atLabel o (v t) + r t := by
  simp_rw [← sub_eq_iff_eq_add']
  apply familyPi
  intro j
  by_cases k : j = o.label
  · subst j
    refine ⟨_,e,?_⟩
    filter_upwards [h] with t ht
    simp [atLabel,ht]
  · simpa only [Pi.sub_apply,atLabel,single_apply,Pi.single_eq_of_ne k,sub_zero] using
      w.off F x l j k

end Model

end
end EPI.Quartet.Conic
