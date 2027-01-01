import EPI.SeamBlocks

/-! The fixed-configuration tangent map. Its first scalar varies the constant term of the initial line. The higher sections carry only the nine other conditions. -/
namespace EPI.Incidence.Coble.Seam
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module
variable {K : Type*} [Field K] {v : Ten → K × K} {f g j : R K}
variable {d n m r : ℕ} {e : FieldOfDefinition →+* K}
open Image


open Bridge BiranII
variable {A : Type*} [CommRing A] {P : Bin A} {B C' : Bin (Bin K)}

variable {x : Point K} {p q : Bin K} {F : H 3 K}

open EPI.Leading

variable {a b : Rat K}

variable {T : Type*} [CommRing T] {u w : Fin (m+1) → A} {c : A}

variable {W R' : Fin (m+1) → R K}

variable {w r g₀ g₁ : Levels → R K}

variable {w' r' : Levels → R K} {z z' : Fin 11 → K}

open EPIShared.ActualAtSitesMatrix
variable {ι : Type*} {l : ι → ℕ}

variable {ξ η : Aux K}

abbrev Layers (v : Ten → K × K) (d : ℕ) :=
  ∀ i : Fin 11, sections v (layer (i.val+d) 0)

abbrev Fixed (v : Ten → K × K) := K × Layers v 1 × Aux K

def entries (v : Ten → K × K) : Fixed v →ₗ[K] (Levels → R K) where
  toFun y := Fin.cases (C y.1) (fun i => (y.2.1 i).val)
  map_add' y b := by
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp
    simp
  map_smul' a y := by
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [smul_eq_C_mul]
    simp

theorem entries_zero (y : Fixed v) : entries v y 0 = C y.1 := rfl
theorem entries_succ (y : Fixed v) (i : Fin 11) :
    entries v y i.succ = (y.2.1 i).val := by simp [entries]

theorem entries_free (x : Point K) (y : Fixed (site x)) : Free x (entries _ y) := by
  refine ⟨⟨_,entries_zero y⟩,fun i => ?_⟩
  refine Fin.cases ?_ (fun i => ?_) i
  · rw [entries_zero]
    apply mem_sections.mpr
    simp [layer,systemClass,ordersOf]
  rw [entries_succ]
  exact (y.2.1 i).property

theorem translated_smul (f : R K) (c : K) (w : Levels → R K) :
    translated f (c • w) = c • translated f w := by
  have l : c • w = fun i => C c * w i := by funext i;exact smul_eq_C_mul ..
  rw [l,translated_left]
  funext i
  exact (smul_eq_C_mul ..).symm

def planes (v : Ten → K × K) (j f : R K) : Fixed v →ₗ[K] (Levels → R K) where
  toFun y := fixedRows j f (entries v y) (inflate trims y.2.2)
  map_add' y b := by
    funext i
    simp only [fixedRows,map_add,translated_add,Pi.add_apply,Prod.snd_add,inflate_add,mul_add,
      add_sub_add_comm]
  map_smul' a y := by
    funext i
    simp only [fixedRows,map_smul,translated_smul,Pi.smul_apply,Prod.smul_snd,
      inflate_smul,smul_sub,mul_smul_comm,RingHom.id_apply]

def fixedMap (v : Ten → K × K) (j f : R K) :=
  (readRows sizes).comp (planes v j f)

end
end EPI.Incidence.Coble.Seam
