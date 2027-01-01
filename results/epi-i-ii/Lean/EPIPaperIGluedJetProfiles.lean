import EPIPaperIJetFlagQuotients

/-! Čech equations for the filtered symmetric powers of an extension
of a line by the distinguished unit, tensored by the marked line.
There is no assumed surjectivity of a map of global sections. -/
namespace EPI.Incidence.Coble.TwoWeights
noncomputable section
set_option autoImplicit false
universe u v w
variable {K : Type u} [Field K]

structure FlagAtlas (K : Type u) [Field K] where
  chart : Type v
  edge : Type w
  fromChart : edge → chart
  toChart : edge → chart
  A : chart → Type u
  B : edge → Type u
  [ringA : ∀ i, CommRing (A i)]
  [ringB : ∀ e, CommRing (B e)]
  [algA : ∀ i, Algebra K (A i)]
  [algB : ∀ e, Algebra K (B e)]
  src : ∀ e, A (fromChart e) →ₐ[K] B e
  dst : ∀ e, A (toChart e) →ₐ[K] B e
  c : ∀ e, (B e)ˣ
  z : ∀ e, B e
  line : ∀ e, (B e)ˣ
  I : ∀ i, ℕ → Ideal (A i)
  descending : ∀ i, Antitone (I i)

attribute [instance] FlagAtlas.ringA FlagAtlas.ringB FlagAtlas.algA FlagAtlas.algB

namespace FlagAtlas
variable (C : FlagAtlas K) {m : ℕ}

abbrev Family (m : ℕ) := ∀ i, Fin (m+1) → C.A i

def cross (e : C.edge) (v : Fin (m+1) → C.B e) (j : Fin (m+1)) :=
  (C.line e : C.B e) * shift (C.c e : C.B e) (C.z e) v j

def consistent (v : C.Family m) (e : C.edge) : Prop :=
  (C.dst e) ∘ v (C.toChart e) =
    C.cross e ((C.src e) ∘ v (C.fromChart e))

theorem cross_add (e : C.edge) (u v : Fin (m+1) → C.B e) :
    C.cross e (u+v) = C.cross e u + C.cross e v := by
  funext j
  simp only [cross,shift,Pi.add_apply,add_mul,Finset.sum_add_distrib,mul_add]

theorem cross_smul (r : K) (e : C.edge) (v : Fin (m+1) → C.B e) :
    C.cross e (r • v) = r • C.cross e v := by
  funext j
  simp only [cross,shift,Pi.smul_apply,smul_mul_assoc,← Finset.smul_sum,mul_smul_comm]

def space (m : ℕ) : Submodule K (C.Family m) where
  carrier := {v | (∀ i, v i ∈ filtered (C.I i) m) ∧ ∀ e, C.consistent v e}
  zero_mem' := by
    refine ⟨fun i => (filtered (C.I i) m).zero_mem, fun e => ?_⟩
    funext j
    simp [cross,shift]
  add_mem' := by
    rintro u v ⟨hu,eu⟩ ⟨hv,ev⟩
    refine ⟨fun i => (filtered (C.I i) m).add_mem (hu i) (hv i),fun e => ?_⟩
    have r (i : C.chart) (f : C.A i →ₐ[K] C.B e) :
        f ∘ (u+v) i = f ∘ u i + f ∘ v i := by ext; simp
    unfold consistent
    rw [r,r,eu e,ev e,cross_add]
  smul_mem' := by
    rintro r v ⟨hv,ev⟩
    refine ⟨fun i => ?_,fun e => ?_⟩
    · intro j
      change r • v i j ∈ _
      rw [Algebra.smul_def]
      exact Ideal.mul_mem_left _ _ (hv i j)
    · have l (i : C.chart) (f : C.A i →ₐ[K] C.B e) :
          f ∘ (r • v) i = r • (f ∘ v i) := by ext; simp
      unfold consistent
      rw [l,l,ev e,cross_smul]

end FlagAtlas
end
end EPI.Incidence.Coble.TwoWeights
