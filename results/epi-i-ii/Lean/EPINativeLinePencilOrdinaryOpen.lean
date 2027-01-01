import Mathlib.AlgebraicGeometry.Geometrically.Connected
import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
import TauCeti.AlgebraicGeometry.Modules.Differentials.Rational
import TauCeti.AlgebraicGeometry.Curves.Smooth
import TauCeti.AlgebraicGeometry.Modules.Differentials.Rank
import TauCeti.RingTheory.IntegralClosure.IntegrallyClosed
import TauCeti.AlgebraicGeometry.Modules.Sections

/-! The actual ratio of two independent line-pencil sections on their
native nonvanishing domain, with a nonempty differential nonvanishing
locus in characteristic zero. This is not a polynomial model or a
hypothesized ordinary point. -/
namespace EPI.NativeLinePencilOrdinaryOpen
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open Scheme.Modules
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry IntermediateField
universe u

theorem actual_native_line_pencil_ordinary_open
    (k : Type u) [Field k] [CharZero k] [IsAlgClosed k]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsIntegral X]
    [IsProper (X ↘ Spec (.of k))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]
    [GeometricallyConnected (X ↘ Spec (.of k))]
    (L : InvertibleSheaf X) (s₀ s₁ : Γ(L.obj,⊤))
    (h₀ : s₀ ≠ 0) (hn : ∀ c : k, s₁ ≠ c • s₀) :
    let U := L.obj.nonvanishingLocus s₀
    let _ : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X
      (X.relativeDifferentials k) := isInvertible_relativeDifferentials (X := X) k
    ∃ r : Γ(X,U),
      r • L.obj.presheaf.map U.leTop.op s₀ = L.obj.presheaf.map U.leTop.op s₁ ∧
      (X.relativeDifferentials k).nonvanishingLocus ((X.universalDerivation k).d r) ≠ ⊥ := by
  let U := L.obj.nonvanishingLocus s₀
  have hU : U ≠ ⊥ := fun h => h₀ ((L.obj.nonvanishingLocus_eq_bot_iff s₀).mp h)
  obtain ⟨x,hx⟩ := (TopologicalSpace.Opens.ne_bot_iff_nonempty U).mp hU
  let : Nonempty U := ⟨⟨x,hx⟩⟩
  let s := L.obj.presheaf.map U.leTop.op s₀
  let t := L.obj.presheaf.map U.leTop.op s₁
  have hGen : U ≤ L.obj.nonvanishingLocus s := by
    dsimp only [s]
    rw [Scheme.Modules.nonvanishingLocus_map]
    exact le_inf le_rfl le_rfl
  obtain ⟨r,hr⟩ := Scheme.Modules.surjective_smul_of_le_nonvanishingLocus hGen t
  have ht : Transcendental k (X.germToFunctionField U r) := by
    intro h
    have hc : IsIntegrallyClosedIn k X.functionField :=
      TauCeti.isIntegrallyClosedIn_of_isAlgClosed
    obtain ⟨c,hc'⟩ := (isIntegrallyClosedIn_iff.mp hc).2 h.isIntegral
    have hrc : r = (X.baseRingToStructurePresheaf k).app (op U) c :=
      X.germToFunctionField_injective U
        (hc'.symm.trans (X.germToFunctionField_baseRingToStructurePresheaf_app U c).symm)
    apply hn c
    apply L.map_injective_of_isIntegral U.leTop
    rw [Scheme.Modules.base_smul_globalSections_eq_baseRingToStructurePresheaf_smul,
      Scheme.Modules.presheaf_map_baseRingToStructurePresheaf_smul]
    exact hr.symm.trans (congrArg (fun a : Γ(X,U) => a • s) hrc)
  let : X.IsCurveOver k := Scheme.IsCurveOver.of_smooth k X
  have hF : TauCeti.IsFunctionField k X.functionField :=
    Scheme.IsCurveOver.isFunctionField (k := k) (X := X)
  let f := X.germToFunctionField U r
  let : FiniteDimensional k⟮f⟯ X.functionField := hF.finiteDimensional_adjoin ht
  let : Algebra.IsSeparable k⟮f⟯ X.functionField := inferInstance
  have hdF : KaehlerDifferential.D k X.functionField f ≠ 0 :=
    TauCeti.D_ne_zero_of_separating ht
  have hd : (X.universalDerivation k).d r ≠ 0 := by
    intro h
    have hh := congrArg (rationalDifferential k U) h
    exact hdF ((rationalDifferential_d k U r).symm.trans
      (hh.trans (map_zero (rationalDifferential k U))))
  let : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X
      (X.relativeDifferentials k) := isInvertible_relativeDifferentials (X := X) k
  exact ⟨r,hr,fun h => hd (((X.relativeDifferentials k).nonvanishingLocus_eq_bot_iff
    ((X.universalDerivation k).d r)).mp h)⟩

end
end EPI.NativeLinePencilOrdinaryOpen
