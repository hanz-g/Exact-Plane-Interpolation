import EPIPaperICommonChainJetSpecialization
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import EPIPaperICommonChainGenericRanks

/-! Support of point values transfers a kernel bound without any common lattice or base field. -/

namespace EPI.FastChain
noncomputable section
set_option autoImplicit false
open Finset
variable {m n k r : ℕ} {a b t : ℤ} {c d e : ℕ → ℤ}

section
/-! A family of linear tests determining a finite-dimensional space has a determining subfamily of size at most its dimension. -/
open Module
variable {K F V W ι : Type*} [Field K] [Field F]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module F W]

def Separates (f : ι → V →ₗ[K] K) :=
  ∀ x : V, (∀ i, f i x = 0) → x=0

theorem Separates.finite [Module.Finite K V] {f : ι → V →ₗ[K] K}
    (h : Separates f) (S : Submodule K V) :
    ∃ s : Finset ι, s.card ≤ finrank K S ∧
        ∀ x ∈ S, (∀ i ∈ s, f i x = 0) → x=0 := by
  classical
  induction S using WellFounded.induction (measure fun U : Submodule K V =>
    finrank K U).wf with
  | h S ih =>
    by_cases e : ∀ x ∈ S, x = (0:V)
    · exact ⟨∅,Nat.zero_le _,fun x hx _ => e x hx⟩
    push Not at e
    obtain ⟨x,hx,hn⟩ := e
    have hi : ∃ i, f i x ≠ 0 := by
      by_contra! u
      exact hn (h x u)
    obtain ⟨i,hi⟩ := hi
    let T := S ⊓ LinearMap.ker (f i)
    have lt : T < S := lt_of_le_not_ge inf_le_left (fun e => hi ((e hx).2))
    have d := Submodule.finrank_lt_finrank_of_lt lt
    obtain ⟨s,hs,ht⟩ := ih T d
    refine ⟨insert i s,(card_insert_le ..).trans (by omega),?_⟩
    intro y hy he
    exact ht y ⟨hy,he i (mem_insert_self ..)⟩ (fun j hj => he _ (mem_insert_of_mem hj))

theorem Separates.choose [Module.Finite K V] {f : ι → V →ₗ[K] K}
    (h : Separates f) :
    ∃ s : Finset ι, s.card ≤ finrank K V ∧
        ∀ x : V, (∀ i ∈ s, f i x = 0) → x=0 := by
  obtain ⟨s,hs,ht⟩ := h.finite ⊤
  rw [finrank_top] at hs
  exact ⟨s,hs,fun x => ht x (Submodule.mem_top)⟩
end

section
/-! No common lattice or base field is needed. Preserving zero coordinates for individual sections suffices. -/
open Module
variable {K F V W ι : Type*} [Field K] [Field F]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module F W]

def transferOn (f : ι → V →ₗ[K] K) (s : Finset ι) (a : s → W →ₗ[F] F) :=
  ∀ x : W, x ≠ 0 → ∃ y : V, y ≠ 0 ∧ ∀ i : s, a i x = 0 → f i y = 0

theorem effective_transfer {f : ι → V →ₗ[K] K} {s : Finset ι}
    (h : ∀ x : V, (∀ i ∈ s, f i x = 0) → x=0)
    {a : s → W →ₗ[F] F} (hx : transferOn f s a) :
    Module.Finite F W ∧ finrank F W ≤ s.card := by
  have sep : Function.Injective (LinearMap.pi a) := by
    intro x x' e
    apply sub_eq_zero.mp
    by_contra hn
    obtain ⟨y,hy,ht⟩ := hx (x-x') hn
    exact hy (h y (fun i hi => ht ⟨i,hi⟩ (by
      rw [map_sub,sub_eq_zero]
      exact congrFun e ⟨i,hi⟩)))
  refine ⟨Module.Finite.of_injective _ sep,?_⟩
  simpa only [finrank_pi,Fintype.card_coe] using LinearMap.finrank_le_finrank_of_injective sep

theorem Separates.transfer [Module.Finite K V] {f : ι → V →ₗ[K] K}
    (h : Separates f)
    (hv : ∀ s : Finset ι, s.card ≤ finrank K V →
      ∃ a : s → W →ₗ[F] F, transferOn f s a) :
    Module.Finite F W ∧ finrank F W ≤ finrank K V := by
  obtain ⟨s,hs,ht⟩ := h.choose
  obtain ⟨a,ha⟩ := hv s hs
  obtain ⟨q,u⟩ := effective_transfer ht ha
  exact ⟨q,u.trans hs⟩

theorem Separates.support [Module.Finite K V] {f : ι → V →ₗ[K] K}
    (h : Separates f) (a : ι → W →ₗ[F] F)
    (hv : ∀ x : W, x ≠ 0 → ∃ y : V, y ≠ 0 ∧ ∀ i, a i x = 0 → f i y = 0) :
    Module.Finite F W ∧ finrank F W ≤ finrank K V := by
  apply h.transfer
  intro s _
  refine ⟨fun i => a i,fun x hx => ?_⟩
  obtain ⟨y,hy,ht⟩ := hv x hx
  exact ⟨y,hy,fun i => ht i⟩
end

section
/-! Point values of cleared columns determine the actual normalized jet kernel, avoiding any finite exceptional set. -/
open Module Polynomial
open EPI.Moment EPI.Moment.Rotation EPI.Moment.Rotation.Wide
open EPI.Moment.Line (column clear Source)
variable {K F : Type*} [Field K] [Field F] {r : Series}
  {b : Fin 3 → K} {E : ℤ}

abbrev Kernel (r : Series) (b : Fin 3 → K) (E : ℤ) := LinearMap.ker (r.jets b E)

def cleared (r : Series) (b : Fin 3 → K) (E : ℤ) (i : Fin r.a) :
    Kernel r b E →ₗ[K] K[X] :=
  (column r.a E (Line.total r.P) r.R (clear r.a r.P b) i.val).comp (Kernel r b E).subtype

theorem cleared_zero (hb : ∀ i, b i ≠ 0) (x : Kernel r b E)
    (h : ∀ i, cleared r b E i x = 0) : x = 0 := by
  apply Subtype.ext
  funext i
  apply Subtype.ext
  have hc := h i
  rw [cleared,LinearMap.comp_apply,Line.column_eq _ i.isLt] at hc
  exact (mul_eq_zero.mp hc).resolve_left ((Line.clear_chain hb r.increasing).nonzero _ i.isLt)

def pointCheck (r : Series) (b : Fin 3 → K) (E : ℤ) (H : Set K)
    (u : Fin r.a × H) : Kernel r b E →ₗ[K] K :=
  (leval u.2.val).comp (cleared r b E u.1)

theorem pointCheck_separates (hb : ∀ i, b i ≠ 0) {H : Set K} (hH : H.Infinite) :
    Separates (K:=K) (V:=↥(Kernel r b E)) (pointCheck r b E H) := by
  intro x hx
  apply cleared_zero hb
  intro i
  apply eq_zero_of_infinite_isRoot
  exact hH.mono (fun _ hz => hx (i,⟨_,hz⟩))

def termCheck (r : Series) (b : Fin 3 → K) (E : ℤ)
    (u : Fin r.a × ℕ) : Kernel r b E →ₗ[K] K :=
  (lcoeff K u.2).comp (cleared r b E u.1)

theorem termCheck_separates (hb : ∀ i, b i ≠ 0) :
    Separates (K:=K) (V:=↥(Kernel r b E)) (termCheck r b E) := by
  intro x hx
  apply cleared_zero hb
  intro i
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro j
  rw [coeff_zero]
  exact hx (i,j)
end

section
/-! At most the special nullity many smooth evaluations need to lift. No compatibility between sectionwise specializations is needed. -/
open Module Polynomial
open EPI.Moment EPI.Moment.Rotation EPI.Moment.Rotation.Wide
open EPI.Moment.Line (column clear Source)
variable {K F : Type*} [Field K] [Field F] {r : Series}
  {b : Fin 3 → K} {E : ℤ}

variable {G : Type*} [AddCommGroup G] [Module F G]

def Sampled (F : Type*) [Field F] (G : Type*) [AddCommGroup G] [Module F G]
    (r : Series) (b : Fin 3 → K) (E : ℤ) :=
  ∃ H : Set K, H.Infinite ∧
    ∀ s : Finset (Fin r.a × H), s.card ≤ finrank K (Kernel r b E) →
      ∃ a : s → G →ₗ[F] F, transferOn (V:=↥(Kernel r b E)) (W:=G)
        (K:=K) (F:=F) (pointCheck r b E H) s a

theorem Sampled.bound (h : Sampled F G r b E) (hb : ∀ i, b i ≠ 0) :
    Module.Finite F G ∧ finrank F G ≤ finrank K (Kernel r b E) := by
  obtain ⟨H,hH,q⟩ := h
  exact (pointCheck_separates hb hH).transfer q

theorem Sampled.vanish (h : Sampled F G r b E) (hb : ∀ i, b i ≠ 0)
    (hi : Function.Injective (r.jets b E)) : finrank F G = 0 := by
  have u := (h.bound hb).2
  rw [Kernel,LinearMap.ker_eq_bot.mpr hi,finrank_bot] at u
  exact Nat.eq_zero_of_le_zero u

theorem Sampled.room (h : Sampled F G r b E) (hb : ∀ i, b i ≠ 0)
    (ht : 0 ≤ t) (he : (finrank K (Kernel r b E) : ℤ) = a-t) :
    finrank F G + t.toNat ≤ a.toNat := by
  have u := (h.bound hb).2
  omega
end

end
end EPI.FastChain
