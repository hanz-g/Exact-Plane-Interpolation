import EPIPaperISexticOriginalCobleDVRSecondGlobalWPolynomialReadback

/-! A dependent operand transport for the actual W readback, before a
particular private chart/arc alias is inserted. This only transports
equal actual frames and equal actual sections. It is neither a frame
existence result nor a new geometric hypothesis. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Scheme.Modules
open EPI.ActualOpenDualFrame
open scoped AlgebraicGeometry Polynomial
set_option autoImplicit false
set_option maxRecDepth 4096
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev AW (v : Fin 10→K×K) := pullback (originalCobleDVRSecondCentralToGlobal K v) ⋙
  pullback (originalCobleDVRSecondGlobalWToCentral K v)
private abbrev A (v : Fin 10→K×K) (t : ℕ) := (AW K v).obj (originalCobleDVRSecondExtendingSource K v t)
private abbrev B (v : Fin 10→K×K) (d : ℕ) := (AW K v).obj (originalCobleDVRSecondExtendingTarget K v d (d/6))

theorem original_actual_W_polynomial_readback_eq_of_dependent_operands
    (v v' : Fin 10→K×K) (hv : v=v') (d t : ℕ)
    (P : OriginalCobleActualWPolynomialFrameChart K v d t)
    (P' : OriginalCobleActualWPolynomialFrameChart K v' d t) (hP : HEq P P')
    (m : A K v t ⟶ B K v d) (m' : A K v' t ⟶ B K v' d) (hm : HEq m m') :
    originalCobleActualWPolynomialReadback K v d t P m =
      originalCobleActualWPolynomialReadback K v' d t P' m' := by
  subst v'
  have hP' : P=P' := eq_of_heq hP
  subst P'
  have hm' : m=m' := eq_of_heq hm
  subst m'
  rfl

end EPIPaperISexticProj.E0AlgebraicSpecialization
