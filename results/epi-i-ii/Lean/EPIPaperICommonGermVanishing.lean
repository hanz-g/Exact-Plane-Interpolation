import EPIPaperICommonGermAlgebra

/-! The whole trace ideal maps to the maximal ideal of the disk, also in positive characteristic. -/
namespace EPI.Incidence.Coble.TwoWeights.Branch
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open EPI.Incidence.Marked hiding X
open Copies (SpecOf)
open ProjectiveMarks BlowCenter IntegralFiber SmoothingWithArcs
open Scheme.IdealSheafData
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix Bridge Hartogs
open EPI.PolynomialJet EPI.Incidence.Coble.Normal Transverse Cusp
open EPI.ActualNormalConnecting
attribute [local instance] Hartogs.over overClosed
attribute [local instance 2100] Field.toCommRing
universe u
variable {K S : Type u} [Field K] [Field S] [Algebra K S]
variable {v : Ten → K × K} {f s : Bin K} {P : Fin 2 → K} {A B D : Div}
variable {ρ : Coord s →ₐ[K] PowerSeries S}

open AlgebraicGeometry.Scheme.Modules
open Lift (atOpen at_comp at_same cut_before)
open IsLocalRing
variable {Z : Scheme.{u}} [Z.Over (Spec (.of K))] {I : Z.IdealSheafData}
  (T : AtTrace (K:=K) I S) {U : Z.Opens} (h : T.g (closedPoint (PowerSeries S)) ∈ U)


attribute [local instance] BinaryFrame.openAlgebra

include h in
theorem AtTrace.trace [QuasiSeparatedSpace Z] (a : IsAffineOpen U) {x : Γ(Z,U)}
    (l : x ∈ I.ideal ⟨U,a⟩) : PowerSeries.X ∣ T.taylor h x := by
  have r : ⊤ ≤ (centre S ≫ T.g) ⁻¹ᵁ U := (centre S).preimage_mono (T.full h)
  have e : x ∈ (centre S ≫ T.g).ker.ideal ⟨U,a⟩ := T.onTrace _ l
  rw [Scheme.Hom.ker_apply,RingHom.mem_ker] at e
  have k : atOpen (centre S) (le_refl ((centre S) ⁻¹ᵁ ⊤)) (atOpen T.g (T.full h) x) = 0 := by
    refine (at_comp (centre S) T.g le_top (T.full h) r x).trans ?_
    have q : ∀ (V : (SpecOf S).Opens) (b : V ≤ (centre S ≫ T.g) ⁻¹ᵁ U),
        atOpen (centre S ≫ T.g) b x = 0 := by
      intro V b
      refine (Lift.cut_after (centre S ≫ T.g) le_rfl (homOfLE b) x).symm.trans ?_
      have t : atOpen (centre S ≫ T.g) le_rfl x = 0 :=
        (ConcreteCategory.congr_hom (centre S ≫ T.g).appLE_eq_app x).trans e
      rw [t,map_zero]
    exact q _ _
  have p : (centre S).appTop (atOpen T.g (T.full h) x) = 0 :=
    (ConcreteCategory.congr_hom (centre S).appLE_eq_app _).symm.trans k
  rw [PowerSeries.X_dvd_iff]
  change PowerSeries.constantCoeff ((Scheme.ΓSpecIso (.of (PowerSeries S))).hom (atOpen T.g (T.full h) x)) = 0
  have z := ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (PowerSeries.constantCoeff (R:=S))))
    (atOpen T.g (T.full h) x)
  exact z.symm.trans ((congrArg (fun y => (Scheme.ΓSpecIso (.of S)).hom y) p).trans (map_zero _))

end
end EPI.Incidence.Coble.TwoWeights.Branch
