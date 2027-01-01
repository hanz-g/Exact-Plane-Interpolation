import EPIPaperICommonSymmetricJetAndPencil
import EPINativeOriginalCrossingSpatialThickening
import EPIPaperIEulerGenus
import EPIPaperISectionCurveDegree

/-! Section powers, conormal degree and a good extension on the original genus two curve -/

namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
open TauCeti.SymmetricAlgebra (homogeneousSubmodule)
universe u v

open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti EPI.NativeSymmetricLineSheaf EPI.NativeSymmetricLineQuotient
open EPI.NativeSymmetricLineGlobalFilteredDivision
open scoped TensorProduct AlgebraicGeometry
variable {X : Scheme.{u}} {V W T : X.Modules}
variable {U O : X.Opens} {m : ℕ}

open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open TopologicalSpace
open CategoryTheory.Limits
open Branch Scheme.IdealSheafData IsLocalRing
variable {K : Type u} [Field K] [X.Over (Spec (.of K))] {J : X.IdealSheafData}
attribute [local instance] openAlgebra
open Filter
variable (P : J.IsEffectiveCartier)
open Hartogs
variable {Y : Scheme.{u}} (g : Y ⟶ X)
attribute [local instance] globalSectionsBaseModule
variable {B : Type u} [AddCommGroup B] [Module K B]
open Module
open EPI.NativeMatchedPoleFirstOrder
variable {M : InvertibleSheaf X}
  (R : EPI.ExtRow (SheafOfModules.unit X.ringCatSheaf) M.obj)
  (I : X.IdealSheafData) (o : Spec (.of K) ⟶ X)
open EPI.NativeProjectedClosedJet EPI.NativeProjectedFixedObstruction
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology)

section
/-! The actual powers of a rational point are Cartier with the required negative degree -/
variable [IsIntegral X] [IsProper (X ↘ Spec (.of K))]
  [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]
open TauCeti.AlgebraicGeometry
attribute [local instance 2100] Field.toCommRing
open EPI.NativeSpatialMarkedCurveLength
variable (p : Spec (.of K) ⟶ X)

theorem point_power_degree (hp : p ≫ (X ↘ Spec (.of K)) = 𝟙 _) (n : ℕ) :
    ∃ D : (p.ker^n).IsEffectiveCartier, D.toInvertibleSheaf.eulerDegree K = -(n : ℤ) := by
  let r := X ↘ Spec (.of K)
  let _ : RelativeDimensionLE 1 r := relativeDimensionLE_of_smoothOfRelativeDimension 1 _
  let _ := TauCeti.geometricallyConnected_of_section hp
  let _ : FiniteDimensional K (Cohomology (InvertibleSheaf.trivial X).obj 0) :=
    Scheme.Modules.finite_cohomology_of_isProper K _ _
  let _ : FiniteDimensional K (Cohomology (InvertibleSheaf.trivial X).obj 1) :=
    Scheme.Modules.finite_cohomology_of_isProper K _ _
  let D := p.ker^n
  let q := D.subschemeι ≫ r
  let _ : D.subscheme.Over (Spec (.of K)) := ⟨q⟩
  let _ : Algebra K Γ(D.subscheme,⊤) := (baseRingToGlobalSections K D.subscheme).toAlgebra
  obtain ⟨C,h,_,l⟩ := actual_native_smooth_curve_rational_section_spatial_length K r p hp n
  let _ : IsFinite q := h
  have e : q.finrank (default : Spec (.of K)) = n := (q.finrank_eq_finrank_of_field rfl default).trans l
  refine ⟨C,?_⟩
  have a := C.eulerDegree_toInvertibleSheaf K D (default : Spec (.of K))
  exact a.trans (congrArg (fun j : ℕ => -(j : ℤ)) e)
end

section
/-! One extension on every marked genus two curve admits the projected test and matched lift -/
variable [IsIntegral X] [IsProper (X ↘ Spec (.of K))]
  [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]
open TauCeti.AlgebraicGeometry
attribute [local instance 2100] Field.toCommRing
open EPI.NativeSpatialMarkedCurveLength
variable (p : Spec (.of K) ⟶ X)
open EPI.Incidence.Coble.CurveEuler
open EPI.Incidence.Coble.Copies (SpecOf)

def hasMatchedPencil (K : Type u) [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
    (M : InvertibleSheaf X) (I : X.IdealSheafData) : Prop :=
  ∃ q : Spec (.of K) ⟶ X, q ≫ (X ↘ Spec (.of K)) = 𝟙 _ ∧
    q (closedPoint K) ∉ I.support ∧
    ∃ (H : q.ker.IsEffectiveCartier)
      (T : EPI.ExtRow (SheafOfModules.unit X.ringCatSheaf) M.obj),
      Function.Surjective (EPI.NativeProjectedFixedObstruction.map K (I^3) T) ∧
      doubleTest (I^3) q T.p ∧ matchedMember M T (I^3) q ∧
      (saturatedSections (T.E ⊗ q.ker.sheaf) → twoArrows K H (I^3) T.p)

theorem exists_for_nine [CharZero K] [IsAlgClosed K] (hp : p ≫ (X ↘ Spec (.of K)) = 𝟙 _)
    (e : M.eulerDegree K = 9) (u : HasGenus (X ↘ Spec (.of K)) 2) :
    hasMatchedPencil K M p.ker := by
  let _ := TauCeti.geometricallyConnected_of_section hp
  obtain ⟨C,d⟩ := point_power_degree p hp 3
  obtain ⟨_,h⟩ := u
  obtain ⟨q,z,n,a⟩ := exists_good_pencil (M:=M) p hp e h C d
  refine ⟨q,z,?_,a⟩
  let _ : IsClosedImmersion p := p.isClosedImmersion_of_comp_eq_id hp
  change q (closedPoint K) ∉ (p.ker.support : Set X)
  rw [Scheme.Hom.support_ker,p.isClosedEmbedding.isClosed_range.closure_eq]
  rintro ⟨y,r⟩
  exact n (r.symm.trans (congrArg p (Subsingleton.elim y (closedPoint K))))
end

section
/-! Recover the conormal degree from rigidity and genus without the total-family Euler calculation -/
open TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualNormalConnecting SectionCurve CurveEuler
attribute [local instance 2100] Field.toCommRing
attribute [local instance] overClosed
variable [IsIntegral J.subscheme] [IsProper (J.subscheme ↘ Spec (.of K))]
  [SmoothOfRelativeDimension 1 (J.subscheme ↘ Spec (.of K))]
  (p : Spec (.of K) ⟶ J.subscheme)

theorem conormal_by_genus {b g : ℕ} (h : NormalData K J b)
    (hp : p ≫ (J.subscheme ↘ Spec (.of K)) = 𝟙 _)
    (r : HasGenus (J.subscheme ↘ Spec (.of K)) g) :
    (conormalBundle P).eulerDegree K = (b : ℤ) + 1 - g := by
  obtain ⟨m,n⟩ := r
  let _ : FiniteDimensional K (Cohomology (InvertibleSheaf.trivial J.subscheme).obj 1) := m
  let _ : RelativeDimensionLE 1 (J.subscheme ↘ Spec (.of K)) := relativeDimensionLE_of_smoothOfRelativeDimension 1 _
  let _ : FiniteDimensional K (Cohomology (InvertibleSheaf.trivial J.subscheme).obj 0) :=
    Scheme.Modules.finite_cohomology_of_isProper K _ _
  have w := eulerCharBelow_trivial_eq_one_sub_genus K (s:=p) hp
  have e := w.trans (congrArg (fun i : ℕ => 1 - (i : ℤ)) n)
  have a := h.rigid
  have z : (conormalBundle P).dual.eulerDegree K = -(b : ℤ) - (1 - (g : ℤ)) := by
    change (normalLine P).eulerDegree K = _
    rw [InvertibleSheaf.eulerDegree,normalLine_eq,e,eulerCharBelow_two,
      Module.finrank_zero_of_subsingleton,h.rank]
    simp
  rw [InvertibleSheaf.eulerDegree_dual] at z
  omega
end

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
