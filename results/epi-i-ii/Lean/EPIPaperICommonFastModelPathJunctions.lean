import EPIPaperICommonFastModelExceptionalTrees
import EPINativeOriginalSwiftBipartitionCRT

/-! I, §7.1. Intersection with a path through its endpoints. Exhausting the original label roster excludes other contacts. -/

namespace EPI.Incidence.Coble.AlgebraicGerm.FastModel
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
open Scheme.IdealSheafData
open EPI.ActualNormalConnecting
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open TwoWeights.BinaryFrame
universe u
variable {K : Type u} [Field K]

section
/-! I, §7.1. A schematic intersection splits when its two traces are disjoint. -/
variable {X : Scheme.{u}} {I J B : X.IdealSheafData}

theorem trace_disjoint (c : (B ⊔ I) ⊔ (B ⊔ J) = ⊤) :
    B ⊔ (I ⊓ J) = (B ⊔ I) ⊓ (B ⊔ J) := by
  apply Scheme.IdealSheafData.ext
  funext U
  have p : IsCoprime (B.ideal U ⊔ I.ideal U) (B.ideal U ⊔ J.ideal U) := by
    rw [Ideal.isCoprime_iff_codisjoint,codisjoint_iff]
    exact congrArg (fun A : X.IdealSheafData => A.ideal U) c
  change B.ideal U ⊔ (I.ideal U ⊓ J.ideal U) =
    (B.ideal U ⊔ I.ideal U) ⊓ (B.ideal U ⊔ J.ideal U)
  refine le_antisymm (le_inf (sup_le_sup_left inf_le_left _) (sup_le_sup_left inf_le_right _)) ?_
  rw [← Ideal.mul_eq_inf_of_isCoprime p,Ideal.sup_mul]
  refine sup_le (Ideal.mul_le_inf.trans (inf_le_left.trans le_sup_left)) ?_
  rw [Ideal.mul_sup]
  exact sup_le (Ideal.mul_le_inf.trans (inf_le_right.trans le_sup_left))
    (Ideal.mul_le_inf.trans le_sup_right)

theorem trace_drop (c : B ⊔ J = ⊤) : B ⊔ (I ⊓ J) = B ⊔ I := by
  rw [trace_disjoint (show (B ⊔ I) ⊔ (B ⊔ J) = ⊤ by rw [c,sup_top_eq]),c,inf_top_eq]

theorem trace_pair (a : B ⊔ I = ⊤) (b : B ⊔ J = ⊤) : B ⊔ (I ⊓ J) = ⊤ :=
  (trace_drop b).trans a
end

section
/-! I, §7.1. A path meeting the root only at opposite ends cuts exactly the two end ideals. -/
variable {X : Scheme.{u}} {I J B : X.IdealSheafData}
variable {f : ℕ → X.IdealSheafData} {n : ℕ}

theorem trace_first (s : ∀ i ≤ n, 0 < i → B ⊔ f i = ⊤) :
    B ⊔ path f n = B ⊔ f 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact (trace_drop (s (n+1) le_rfl (by omega))).trans
      (ih (fun i u => s i (by omega)))

theorem trace_ends {P Q : X.IdealSheafData} (h : 0 < n)
    (left : B ⊔ f 0 = P) (right : B ⊔ f n = Q) (sep : P ⊔ Q = ⊤)
    (s : ∀ i, 0 < i → i < n → B ⊔ f i = ⊤) : B ⊔ path f n = P ⊓ Q := by
  cases n with
  | zero => omega
  | succ n =>
    have p : B ⊔ path f n = P :=
      (trace_first (fun i u v => s i v (by omega))).trans left
    change B ⊔ (path f n ⊓ f (n+1)) = _
    exact (trace_disjoint (by rw [p,right,sep])).trans (by rw [p,right])

theorem trace_none (s : ∀ i ≤ n, B ⊔ f i = ⊤) : B ⊔ path f n = ⊤ :=
  (trace_first (fun i u _ => s i u)).trans (s 0 (Nat.zero_le _))

theorem paths_separate {g : ℕ → X.IdealSheafData} {m : ℕ}
    (s : ∀ i ≤ n, ∀ j ≤ m, f i ⊔ g j = ⊤) : path f n ⊔ path g m = ⊤ := by
  rw [sup_comm]
  apply trace_none
  intro i hi
  rw [sup_comm]
  exact trace_none (s i hi)
end

section
/-! I, §7.1. Exhaust the original label bijection to exclude any edge between the two interiors. -/
open EPI.Incidence.Marked FastContacts FastCurve

theorem swap_end {α : Label} {A B : Vertex} (h : joins α A B) : joins α B A :=
  h.symm

theorem incident {A B : Vertex} (h : ∃ α : Label, joins α A B) :
    (∃ k, (A = longVertices k ∧ B = longVertices (k+1)) ∨
      (B = longVertices k ∧ A = longVertices (k+1))) ∨
    ∃ k, (A = shortVertices k ∧ B = shortVertices (k+1)) ∨
      (B = shortVertices k ∧ A = shortVertices (k+1)) := by
  have t {α : Label} {C D : Vertex} (u : joins α A B) (v : joins α C D) :
      (A = C ∧ B = D) ∨ (B = C ∧ A = D) := by
    rcases u with u|u <;> rcases v with v|v
    · exact .inl ⟨u.1.trans v.1.symm,u.2.trans v.2.symm⟩
    · exact .inr ⟨u.2.trans v.2.symm,u.1.trans v.1.symm⟩
    · exact .inr ⟨u.1.trans v.1.symm,u.2.trans v.2.symm⟩
    exact .inl ⟨u.2.trans v.2.symm,u.1.trans v.1.symm⟩
  obtain ⟨α,k⟩ := h
  obtain ⟨i,rfl⟩ := walks.2.2.1.surjective α
  cases i with
  | inl i => exact .inl ⟨i,t k (consecutive.1 i)⟩
  | inr i => exact .inr ⟨i,t k (consecutive.2 i)⟩

theorem no_cross {i : Fin 16} {j : Fin 6} (a : i ≠ 0) (b : j ≠ 0) :
    ¬ ∃ α, joins α (longVertices i) (shortVertices j) := by
  intro h
  rcases incident h with ⟨k,⟨_,u⟩|⟨u,_⟩⟩|⟨k,⟨u,_⟩|⟨_,u⟩⟩
  · exact b ((vertices_simple.2.2 _ _).mp u.symm).2
  · exact b ((vertices_simple.2.2 _ _).mp u.symm).2
  · exact a ((vertices_simple.2.2 _ _).mp u).1
  · exact a ((vertices_simple.2.2 _ _).mp u).1
end

section
/-! I, §7.1. The four neighbours of the strict line are the first and last vertices in the two paths. -/
open EPI.Incidence.Marked FastContacts FastCurve

theorem next_to_zero {m : ℕ} [NeZero m] (t : 1 < m) {i k : Fin m}
    (a : (0 = k ∧ i = k+1) ∨ (i = k ∧ 0 = k+1)) : i.val = 1 ∨ i.val+1 = m := by
  have z := Fin.val_add_eq_ite k (1 : Fin m)
  rw [Fin.val_one' m,Nat.mod_eq_of_lt t] at z
  rcases a with ⟨rfl,rfl⟩|⟨rfl,y⟩
  · simp only [zero_add,Fin.val_one' m,Nat.mod_eq_of_lt t,true_or]
  rw [← y] at z
  simp only [Fin.val_zero] at z
  split at z <;> omega

theorem root_neighbours {B : Vertex} (h : ∃ α, joins α lineV B) :
    (∃ i : Fin 16, B = longVertices i ∧ (i.val = 1 ∨ i.val+1 = 16)) ∨
    ∃ i : Fin 6, B = shortVertices i ∧ (i.val = 1 ∨ i.val+1 = 6) := by
  rcases incident h with ⟨k,⟨u,v⟩|⟨v,u⟩⟩|⟨k,⟨u,v⟩|⟨v,u⟩⟩
  · exact .inl ⟨_,v,next_to_zero (k:=k) (by decide) (.inl ⟨vertices_simple.1 ((show longVertices 0 = lineV from rfl).trans u),rfl⟩)⟩
  · exact .inl ⟨_,v,next_to_zero (k:=k) (by decide) (.inr ⟨rfl,vertices_simple.1 ((show longVertices 0 = lineV from rfl).trans u)⟩)⟩
  · exact .inr ⟨_,v,next_to_zero (k:=k) (by decide) (.inl ⟨vertices_simple.2.1 ((show shortVertices 0 = lineV from rfl).trans u),rfl⟩)⟩
  · exact .inr ⟨_,v,next_to_zero (k:=k) (by decide) (.inr ⟨rfl,vertices_simple.2.1 ((show shortVertices 0 = lineV from rfl).trans u)⟩)⟩
end

end
end EPI.Incidence.Coble.AlgebraicGerm.FastModel
