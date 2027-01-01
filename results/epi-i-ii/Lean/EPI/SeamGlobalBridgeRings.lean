import EPI.SeamGlobalBridgeStage

/-! The original transformed normal equations as finite split algebras over the same base opens. -/
namespace EPI.Incidence.Coble.GlobalBridge
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
open scoped AlgebraicGeometry
universe u
open EPI.Incidence.Coble.LineScheme EPI.Incidence.Coble.Copies
open EPI.Incidence.Coble.SplitSections EPI.Incidence.Coble.NodeLocal
open EPI.Incidence.Coble.LocalDisk
variable {K A : Type u} [Field K] [CommRing A] [Algebra K A]
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Image EPI.Incidence.Coble.ParameterOpen
variable {e : FieldOfDefinition →+* K} {F : H 3 K} {i k : Fin 2}
variable {U W : ParameterOpen.Window e F} {Q Q' : NormalBase.Quartics (point e)}
open EPI.Incidence.Coble.ProjectiveRows
variable (U : ParameterOpen.Window e F) (Q : NormalBase.Quartics (point e)) (i : Fin 2)
inductive Side where
  | fast
  | slow

def number : Side → ℕ
  | .fast => 11
  | .slow => 1

def parameter (e : FieldOfDefinition →+* K) : (s : Side) → Fin (number s) → K
  | .fast => Bridge.parameters (point e)
  | .slow => fun _ => 0

variable (b : Bool)

def coeffs := ProjectiveRows.matrix e U.fast U.slow (first K b) (second K b)
  (pointMap U Q i b).toRingHom

def equation : Side → Polynomial (Stage U Q i b)
  | .fast => BridgeProduct.fastChart (coeffs U Q i b)
    (MvPolynomial.map (pointMap U Q i b).toRingHom (SplitSections.fastForm U.fast))
  | .slow => BridgeProduct.slowChart (coeffs U Q i b)
    (MvPolynomial.map (pointMap U Q i b).toRingHom (SplitSections.slowForm U.slow))

abbrev polynomialRingAt {R : Type u} [CommRing R] (P : Polynomial R) :=
  Polynomial R ⧸ Ideal.span {P}

abbrev RingOf (s : Side) := polynomialRingAt (equation U Q i b s)

variable [CharZero K] [IsAlgClosed K]

def solution : (s : Side) → RingOf U Q i b s ≃ₐ[Stage U Q i b] (Fin (number s) → Stage U Q i b)
  | .fast => (BridgeProduct.display (rows U Q i b)).fast
  | .slow => (BridgeProduct.display (rows U Q i b)).slow.trans
    (AlgEquiv.funUnique (Stage U Q i b) (Fin 1) (Stage U Q i b)).symm

end
end EPI.Incidence.Coble.GlobalBridge
