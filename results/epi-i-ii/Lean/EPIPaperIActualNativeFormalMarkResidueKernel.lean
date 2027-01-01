import EPIPaperICommonGermVanishing

/-! For the very same formal disk and its actual closed marking, the
constant coefficient is exactly residue evaluation on every affine
neighborhood, not merely a lower bound on orders. -/
namespace EPI.Incidence.Coble.TwoWeights.Branch
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open EPI.Incidence.Marked hiding X
open Copies (SpecOf)
open Scheme.IdealSheafData
open AlgebraicGeometry.Scheme.Modules
open Lift (atOpen at_comp)
open IsLocalRing
universe u
variable {K S : Type u} [Field K] [Field S] [Algebra K S]
variable {Z : Scheme.{u}} [Z.Over (Spec (.of K))] {I : Z.IdealSheafData}

theorem AtTrace.actual_mark_residue_kernel (T : AtTrace (K:=K) I S)
    {U : Z.Opens} (h : T.g (closedPoint (PowerSeries S)) ∈ U)
    (a : IsAffineOpen U) (x : Γ(Z,U)) :
    PowerSeries.constantCoeff (T.read h x) = 0 ↔
      x ∈ (centre S ≫ T.g).ker.ideal ⟨U,a⟩ := by
  let g := centre S ≫ T.g
  have r : ⊤ ≤ g ⁻¹ᵁ U := (centre S).preimage_mono (T.full h)
  have hComp : (centre S).appTop (atOpen T.g (T.full h) x) = atOpen g r x := by
    have k := at_comp (centre S) T.g le_top (T.full h) r x
    exact (ConcreteCategory.congr_hom (centre S).appLE_eq_app _).symm.trans k
  have hRead : PowerSeries.constantCoeff (T.read h x) =
      (Scheme.ΓSpecIso (.of S)).hom (atOpen g r x) := by
    change PowerSeries.constantCoeff ((Scheme.ΓSpecIso (.of (PowerSeries S))).hom
      (atOpen T.g (T.full h) x)) = _
    have z := ConcreteCategory.congr_hom
      (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (PowerSeries.constantCoeff (R:=S))))
      (atOpen T.g (T.full h) x)
    exact z.symm.trans (congrArg (fun y => (Scheme.ΓSpecIso (.of S)).hom y) hComp)
  rw [hRead, map_eq_zero_iff _ ((ConcreteCategory.bijective_of_isIso
    (Scheme.ΓSpecIso (.of S)).hom).injective)]
  change atOpen g r x = 0 ↔ x ∈ g.ker.ideal ⟨U,a⟩
  rw [Scheme.Hom.ker_apply,RingHom.mem_ker]
  have hTop : g ⁻¹ᵁ U = ⊤ := top_unique r
  have w : ∀ (V : (SpecOf S).Opens) (e : V = g ⁻¹ᵁ U),
      atOpen g e.le x = 0 ↔ g.app U x = 0 := by
    rintro _ rfl
    change (g.appLE U (g ⁻¹ᵁ U) le_rfl).hom x = 0 ↔ (g.app U).hom x = 0
    have e' : (g.appLE U (g ⁻¹ᵁ U) le_rfl).hom x = (g.app U).hom x :=
      ConcreteCategory.congr_hom (g.appLE_eq_app (U:=U)) x
    rw [e']
  exact w ⊤ hTop.symm

end
end EPI.Incidence.Coble.TwoWeights.Branch
