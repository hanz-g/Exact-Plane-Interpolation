import TauCeti.AlgebraicGeometry.Modules.FittingIdeal.Pullback
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
import TauCeti.AlgebraicGeometry.ResidueField
import Mathlib.Topology.Semicontinuity.Basic

/-! Paper II Lemma 2.5: the genuine rank-open foundation for
arbitrary algebraic parameter schemes, not just polynomial matrices on
the original big cell. The dimension is the global sections of the
actual pullback to the residue-field point. Its rank-jump closed set is
the literal Fitting ideal sheaf of the same finite-type module. -/
namespace BiranII.NativeResidualFibreDimensionSemicontinuity
open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

def nativeResidualFibreDimension {X : Scheme.{u}} (M : X.Modules) (x : X) : ℕ :=
  Module.finrank (X.residueField x)
    Γ((Scheme.Modules.pullback (X.fromSpecResidueField x)).obj M,⊤)

/-- The complement of the actual Fitting ideal support is exactly the
locus where the true residue-field fibre dimension is at most k. -/
theorem actual_native_residual_fibre_dimension_le_iff
    {X : Scheme.{u}} (M : X.Modules) [M.IsQuasicoherent] [M.IsFiniteType]
    (x : X) (k : ℕ) :
    nativeResidualFibreDimension M x ≤ k ↔
      x ∈ (M.fittingIdeal
        (fun U => M.finite_sections_of_isAffineOpen U.val U.property) k).support.compl := by
  let hM (U : X.affineOpens) : Module.Finite Γ(X,U) Γ(M,U) :=
    M.finite_sections_of_isAffineOpen U.val U.property
  let I := M.fittingIdeal hM k
  let z := X.fromSpecResidueField x
  let Y := Spec (X.residueField x)
  let P : Y.Modules := (Scheme.Modules.pullback z).obj M
  let _ : P.IsQuasicoherent := inferInstance
  let _ : P.IsFiniteType := inferInstance
  let hP (U : Y.affineOpens) : Module.Finite Γ(Y,U) Γ(P,U) :=
    P.finite_sections_of_isAffineOpen U.val U.property
  let _ : Module.Finite (X.residueField x) Γ(P,⊤) := P.finite_moduleSpecΓ
  have hFit : P.fittingIdeal hP k = I.comap z :=
    Scheme.Modules.fittingIdeal_pullback z M k
  let U : Y.affineOpens := ⟨⊤,isAffineOpen_top Y⟩
  let J := TauCeti.fittingIdeal (X.residueField x) Γ(P,⊤) k
  let f := (Scheme.ΓSpecIso (X.residueField x)).inv.hom
  have hEval : (P.fittingIdeal hP k).ideal U = J.map f :=
    P.fittingIdeal_ideal_top_Spec hP k
  have hAff : P.fittingIdeal hP k = ⊤ ↔ (P.fittingIdeal hP k).ideal U = ⊤ := by
    constructor
    · intro he
      rw [he]
      rfl
    · intro he
      apply Scheme.IdealSheafData.ext_of_isAffine
      exact he
  have hMap : J.map f = ⊤ ↔ J = ⊤ :=
    Ideal.map_eq_top_of_bijective f
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (X.residueField x)).inv)
  have hPtop : P.fittingIdeal hP k = ⊤ ↔ J = ⊤ := by
    rw [hAff,hEval]
    exact hMap
  have hDim : J = ⊤ ↔ nativeResidualFibreDimension M x ≤ k :=
    TauCeti.fittingIdeal_eq_top_iff_finrank_le
  have hComp : I.comap z = ⊤ ↔ x ∈ I.support.compl := by
    rw [Scheme.IdealSheafData.comap_eq_top_iff]
    constructor
    · intro hz
      have hmem : IsLocalRing.closedPoint (X.residueField x) ∈ z ⁻¹ᵁ I.support.compl :=
        hz.ge (Opens.mem_top _)
      have hx' := (Scheme.Hom.mem_preimage z).mp hmem
      change X.fromSpecResidueField x (IsLocalRing.closedPoint (X.residueField x)) ∈
        I.support.compl at hx'
      have hPoint : X.fromSpecResidueField x (IsLocalRing.closedPoint (X.residueField x)) = x :=
        Scheme.fromSpecResidueField_apply x (IsLocalRing.closedPoint (X.residueField x))
      exact Eq.mp (congrArg (fun y : X => y ∈ I.support.compl) hPoint) hx'
    · intro hx
      exact Scheme.fromSpecResidueField_preimage_eq_top x hx
  change nativeResidualFibreDimension M x ≤ k ↔ x ∈ I.support.compl
  exact hDim.symm.trans (hPtop.symm.trans
    ((show P.fittingIdeal hP k = ⊤ ↔ I.comap z = ⊤ by rw [hFit]).trans hComp))

/-- Genuine upper semicontinuity of the residue-field fibre dimension
of any finite-type quasi-coherent module on any scheme. No affine,
irreducible, flatness, or projectivity hypothesis is needed. -/
theorem actual_native_residual_fibre_dimension_upperSemicontinuous
    {X : Scheme.{u}} (M : X.Modules) [M.IsQuasicoherent] [M.IsFiniteType] :
    UpperSemicontinuous (nativeResidualFibreDimension M) := by
  refine upperSemicontinuous_iff_isOpen_preimage.2 fun n => ?_
  cases n with
  | zero => simp
  | succ k =>
    let I := M.fittingIdeal
      (fun U => M.finite_sections_of_isAffineOpen U.val U.property) k
    have hSet : {x : X | nativeResidualFibreDimension M x < k+1} =
        (I.support.compl : Set X) := by
      ext x
      change nativeResidualFibreDimension M x < k+1 ↔ x ∈ I.support.compl
      exact Nat.lt_succ_iff.trans (actual_native_residual_fibre_dimension_le_iff M x k)
    change IsOpen {x : X | nativeResidualFibreDimension M x < k+1}
    rw [hSet]
    exact I.support.compl.isOpen

end
end BiranII.NativeResidualFibreDimensionSemicontinuity
