import EPI.VarySlopes

/-! The same dual numbers can be placed on individual coefficients or on the full polynomial. The comparison is a ring homomorphism. -/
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


def realHom (K : Type*) [Field K] : Bin K →+* D (Bin K) where
  toFun := Bridge.fixed
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := TrivSqZeroExt.ext rfl (zero_add _).symm
  map_mul' a b := by
    rw [Bridge.fixed,Bridge.fixed,Bridge.fixed,jet_mul,mul_zero,mul_zero,zero_add]

def constantHom (K : Type*) [Field K] : D K →+* D (Bin K) where
  toFun := dc
  map_zero' := by change jet (C (0:K)) (C 0) = _; rw [map_zero];rfl
  map_one' := by change jet (C (1:K)) (C 0) = _; rw [map_one,map_zero];rfl
  map_add' a b := by
    apply TrivSqZeroExt.ext <;> simp [dc]
  map_mul' a b := by
    apply TrivSqZeroExt.ext <;> simp [dc]

def dual (K : Type*) [Field K] : Bin (D K) →+* D (Bin K) :=
  eval₂Hom (constantHom K) (fun i => realHom K (X i))

theorem dual_C (a : D K) : dual K (C a) = dc a := eval₂Hom_C _ _ _
theorem dual_X (i : Fin 2) : dual K (X i) = Bridge.fixed (X i) := eval₂Hom_X' _ _ _

theorem dual_expansion (A : Arc π) (F : Bin S) :
    Expansion A (dual K (MvPolynomial.map A.first F)).fst
      (dual K (MvPolynomial.map A.first F)).snd (MvPolynomial.map π.generic F) := by
  induction F using MvPolynomial.induction_on with
  | C a =>
    rw [map_C,dual_C,map_C]
    exact Expansion.constant
      (show Lead A (A.first a).fst (A.first a).snd (π.generic a) from ⟨a,rfl,rfl⟩)
  | add a b u v => simp only [map_add]; exact u.add v
  | mul_X a i u =>
    simp only [map_mul,map_X,dual_X]
    let b := dual K (MvPolynomial.map A.first a)
    rw [show b * Bridge.fixed (X i) = jet (b.fst * X i) (b.fst * 0 + X i * b.snd) from
      jet_mul b.fst b.snd (X i) 0]
    exact u.mul (Expansion.variable' A i)

end
end EPI.Incidence.Coble.Deform
