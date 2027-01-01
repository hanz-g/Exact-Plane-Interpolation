import EPI.SeamMixedWeights

/-! The 20 diagonal entries generate the unit ideal for every unimodular parameter. -/
namespace EPI.Incidence.Coble.MixedInverse
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPIOneMarkedRees EPI.PolynomialJet Image MvPolynomial
open EPI.Incidence.Coble.NormalBase
variable {K A B : Type*} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
variable {e : FieldOfDefinition →+* K} {x : Point K} {j : Ten} {n : Node}
variable {p : K × K} {F G : H 3 K} {d : ℕ} {Q : Quartics (point e)}
variable {u v w : Fin 2 → A} {P R : Fin 3 → A} {a b c : A} {i k : Fin 2}
variable {I : Ideal A} {r s : Branch}

theorem ordinary_entry (p : IsCoprime (u 0) (u 1)) (l : I.IsPrime) : ∃ i, u i ∉ I := by
  by_contra! h
  exact BridgeProduct.no_common l p (h 0) (h 1)

theorem some_entry (e : FieldOfDefinition →+* K) (p : IsCoprime (u 0) (u 1)) (l : I.IsPrime) :
    ∃ j i, entry e j i u ∉ I := by
  obtain ⟨j,h⟩ := some_weight e p l
  obtain ⟨i,k⟩ := ordinary_entry p l
  exact ⟨j,i,fun d => (l.mem_or_mem d).elim h (fun v => k (l.mem_of_pow_mem 4 v))⟩

theorem entry_span (e : FieldOfDefinition →+* K) (p : IsCoprime (u 0) (u 1)) :
    Ideal.span (Set.range (fun x : Ten × Fin 2 => entry e x.1 x.2 u)) = ⊤ := by
  by_contra t
  obtain ⟨I,w,g⟩ := Ideal.exists_le_maximal _ t
  obtain ⟨j,i,h⟩ := some_entry e p w.isPrime
  exact h (g (Ideal.subset_span ⟨(j,i),rfl⟩))

theorem cancel_entries (e : FieldOfDefinition →+* K) (p : IsCoprime (u 0) (u 1))
    (h : ∀ j i, entry e j i u * a = 0) : a = 0 := by
  apply Moments.detect
  intro I w
  obtain ⟨j,i,t⟩ := some_entry e p w
  exact ⟨_,t,h j i⟩
end
end EPI.Incidence.Coble.MixedInverse
