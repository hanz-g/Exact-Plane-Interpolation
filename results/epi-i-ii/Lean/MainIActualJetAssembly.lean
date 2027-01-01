import BiranIICommonPlane
import BiranIIBubbleCokernel
import BiranIISplit

/-! Independent conditional assembly of Paper I, Theorem A on the actual affine plane Hasse-jet
map. This does not prove the two geometric witness tests nor the identification of the jet
kernel with sections on the blown-up scheme. -/
namespace PaperOneEndpoints
open BiranII LinearMap Module
noncomputable section
variable {K ι : Type*} [Field K] {n : ι → ℕ} {p : ι → K × K}

private def padOne {d : ℕ} (v : Lower K d) : Lower K (d+1) :=
  Fin.snoc (α := fun i : Fin (d+1) => Layer K i.val) v 0

private theorem padSite {d : ℕ} (v : Lower K d) :
    atSites n p (d+1) (padOne v) = atSites n p d v := by
  rw [split_sites]
  simp only [padOne, Fin.snoc_castSucc, Fin.snoc_last, LinearMap.coprod_apply, map_zero, add_zero]

private theorem padInj {d : ℕ} : Function.Injective (padOne (K := K) (d := d)) := by
  intro v w e
  funext i
  simpa only [padOne,Fin.snoc_castSucc] using congrFun e i.castSucc

private theorem injDown {i j : ℕ} (le : i ≤ j) :
    Function.Injective (atSites n p j) → Function.Injective (atSites n p i) := by
  induction j, le using Nat.le_induction with
  | base => exact id
  | succ j _ ih =>
    intro h
    apply ih
    intro a b e
    apply padInj
    apply h
    simpa only [padSite] using e

private theorem surjUp {i j : ℕ} (le : i ≤ j) (h : Function.Surjective (atSites n p i)) :
    Function.Surjective (atSites n p j) := by
  induction j, le using Nat.le_induction with
  | base => exact h
  | succ j _ ih =>
    intro z
    obtain ⟨v,hv⟩ := ih z
    exact ⟨padOne v,(padSite v).trans hv⟩

variable [Fintype ι]

private theorem exactFromInj {d : ℕ} (h : Function.Injective (atSites n p d))
    (le : tri d ≤ jetLength n) : planeExact n p d :=
  ((space_empty n p d).mpr h).trans (Nat.sub_eq_zero_of_le le).symm

private theorem exactFromOnto {d : ℕ} (h : Function.Surjective (atSites n p d)) :
    planeExact n p d := by
  have e := (atSites n p d).finrank_range_add_finrank_ker
  rw [range_eq_top.mpr h,finrank_top,target_dimension,lower_dimension] at e
  unfold planeExact planeDim
  omega

/-- The lower and upper tests may use *different* complex configurations.
When the lower source is square, the upper witness is not requested. -/
def CriticalWitnesses (K : Type*) [Field K] {ι : Type*} [Fintype ι] (n : ι → ℕ) : Prop :=
  ∃ k, critical (jetLength n) k ∧
    (∃ p : ι → K × K, Function.Injective (atSites n p k)) ∧
    (tri k < jetLength n → ∃ q : ι → K × K, Function.Surjective (atSites n q (k+1)))

theorem allDegreesOfWitnesses [CharZero K] (w : CriticalWitnesses K n) (D : ℕ) :
    genericExact K n (D+1) := by
  obtain ⟨k, hk, ⟨p,hp⟩, upper⟩ := w
  by_cases le : D+1 ≤ k
  · exact generic_of_one n p (D+1)
      (exactFromInj (injDown le hp) ((tri_mono le).trans hk.1))
  · have le' : k+1 ≤ D+1 := by omega
    by_cases lt : tri k < jetLength n
    · obtain ⟨q,hq⟩ := upper lt
      exact generic_of_one n q (D+1) (exactFromOnto (surjUp le' hq))
    · have eq : jetLength n = tri k := le_antisymm (le_of_not_gt lt) hk.1
      have hq := space_onto n p k eq.le (exactFromInj hp hk.1)
      exact generic_of_one n p (D+1) (exactFromOnto (surjUp (by omega : k ≤ D+1) hq))

/-- One countable family of principal open conditions. Its intersection meets every
nonempty principal open. At every point of this intersection all integral degrees
and orders work, including the actual isomorphism on the zero-Euler locus. -/
theorem tenVeryGeneral [CharZero K] [Uncountable K]
    (w : ∀ m : ℕ, CriticalWitnesses K (fun _ : Fin 10 => m)) :
    ∃ P : (ℕ × ℕ) → MvPolynomial (Fin 10 × Bool) K,
      (∀ U : (Fin 10 → K × K) → Prop, principalGood U →
        ∃ p, U p ∧ ∀ a, MvPolynomial.eval (components p) (P a) ≠ 0) ∧
      ∀ p, (∀ a, MvPolynomial.eval (components p) (P a) ≠ 0) →
        Function.Injective p ∧ ∀ m D : ℕ,
          planeDim (fun _ : Fin 10 => m) p (D+1) = tri (D+1) - 10 * tri m ∧
          ((2*D+3)^2 + 9 = 10*(2*m+1)^2 →
            Function.Bijective (atSites (fun _ : Fin 10 => m) p (D+1))) := by
  classical
  let good := fun a : ℕ × ℕ => allDegreesOfWitnesses (w a.1) a.2
  let P := fun a : ℕ × ℕ => Classical.choose (good a)
  have cert (a : ℕ × ℕ) :
      (∃ p, MvPolynomial.eval (components p) (P a) ≠ 0) ∧
      ∀ p, MvPolynomial.eval (components p) (P a) ≠ 0 →
        Function.Injective p ∧ planeExact (fun _ : Fin 10 => a.1) p (a.2+1) :=
    Classical.choose_spec (good a)
  refine ⟨P,?_,?_⟩
  · intro U hU
    let H : Option (ℕ × ℕ) → (Fin 10 → K × K) → Prop
      | none => U
      | some a => fun p => MvPolynomial.eval (components p) (P a) ≠ 0
    have hh : ∀ a, principalGood (H a) := by
      intro a
      cases a with
      | none => exact hU
      | some b => exact ⟨P b,(cert b).1,fun _ he => he⟩
    obtain ⟨p,hp⟩ := countable_open H hh
    exact ⟨p,hp none,fun a => hp (some a)⟩
  · intro p hp
    refine ⟨((cert (0,0)).2 p (hp (0,0))).1,?_⟩
    intro m D
    have he := ((cert (m,D)).2 p (hp (m,D))).2
    have el : jetLength (fun _ : Fin 10 => m) = 10 * tri m := by simp [jetLength]
    refine ⟨?_,?_⟩
    · simpa only [planeExact,el] using he
    · intro pell
      have hnum : tri (D+1) = 10 * tri m := by
        nlinarith [tri_double (D+1),tri_double m]
      have square : tri (D+1) = jetLength (fun _ : Fin 10 => m) := hnum.trans el.symm
      have h0 : planeDim (fun _ : Fin 10 => m) p (D+1) = 0 := by
        simpa only [planeExact,square,Nat.sub_self] using he
      exact ⟨(space_empty _ p (D+1)).mp h0,space_onto _ p (D+1) square.ge he⟩
end
end PaperOneEndpoints
