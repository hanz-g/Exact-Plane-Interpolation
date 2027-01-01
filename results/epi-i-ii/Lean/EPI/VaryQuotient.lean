import EPI.VaryRealize

/-! Identification of the entire cokernel with the space of eleven differences. Every cokernel class admits a readable representative, and the class is determined by its reading. -/
namespace EPI.Incidence.Coble.Deform
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module
open Image Bridge BiranII EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
variable {K L S : Type*} [Field K] [Field L] [CommRing S] {π : Place S K L}
variable {x : Point K} {x' : Point L} {e : FieldOfDefinition →+* K}
variable {f p q j : R K} {f' p' q' j' : R L} {m n d : ℕ}

variable {a b : Rat K} {a' b' : Rat L}

variable {w r g y : Levels → R K} {w' r' g' y' : Levels → R L}
variable {A : Arc π} {φ : K →+* L} {df : R K}

variable {F : H 3 K} {U : Fin 2 → K} {U' : Fin 2 → L}
variable {dy : Levels → R K} {v' : Ten → L × L}


theorem graph_bijective [CharZero K] [IsAlgClosed K] (e : FieldOfDefinition →+* K)
    (z : Equation (point e) F) (u : Aligned (point e) f)
    (s : Supplies (point e) f ⊤) :
    Function.Bijective (forget (point e) (affine F) f ⊤) ∧
      Function.Bijective (observe (point e) (affine F) f ⊤) := by
  have t := forget_injective e (Seam.node e z) u ⊤
  have b := observe_onto (affine F) s
  have k := LinearMap.finrank_le_finrank_of_injective t
  have p := LinearMap.finrank_le_finrank_of_surjective b
  have h : finrank K (Obstructions (point e) (affine F) f) = finrank K (Fin 11 → K) := by
    rw [finrank_pi,Fintype.card_fin]
    exact fixed_cokernel e z u
  exact ⟨⟨t,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (le_antisymm k (h.le.trans p))).mp t⟩,⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (le_antisymm (k.trans h.le) p)).mpr b,b⟩⟩

def identification [CharZero K] [IsAlgClosed K] (e : FieldOfDefinition →+* K)
    (z : Equation (point e) F) (u : Aligned (point e) f)
    (s : Supplies (point e) f ⊤) :
    Obstructions (point e) (affine F) f ≃ₗ[K] (Fin 11 → K) :=
  (LinearEquiv.ofBijective _ (graph_bijective e z u s).1).symm.trans
    (LinearEquiv.ofBijective _ (graph_bijective e z u s).2)

theorem on_response [CharZero K] [IsAlgClosed K] (e : FieldOfDefinition →+* K)
    (z : Equation (point e) F) (u : Aligned (point e) f)
    (s : Supplies (point e) f ⊤) {q : Fin 11 → K} (r : Response (point e) f dy q) :
    identification e z u s (residue (point e) (affine F) f dy) = q := by
  let a : graph (point e) (affine F) f ⊤ :=
    ⟨(residue (point e) (affine F) f dy,q),dy,Submodule.mem_top,rfl,r⟩
  let d := LinearEquiv.ofBijective _ (graph_bijective e z u s).1
  let p := LinearEquiv.ofBijective _ (graph_bijective e z u s).2
  change p (d.symm (d a)) = q
  rw [d.symm_apply_apply]
  rfl

end
end EPI.Incidence.Coble.Deform
