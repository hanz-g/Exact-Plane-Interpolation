import EPIPaperICommonSymmetricRanksOnKernels
import EPINativeFirstIdealResidueWedge
import EPINativeCurveBasepointFreePencil

/-! One nowhere zero member gives the general member in every basis of the projected kernel -/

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
open TauCeti.AlgebraicGeometry
attribute [local instance 2100] Field.toCommRing
open EPI.NativeProjectedClosedJet EPI.NativeClosedBundleSectionKernel
open Opposite
open EPI.NativeFirstIdealResidueWedge EPI.NativeCurveBasepointFreePencil

section
/-! A two-dimensional space containing a nowhere zero section is free of base points in every basis -/
def zeroFree (V : X.Modules) (s : Γ(V,⊤)) : Prop :=
  ∀ x : X, (X.fromSpecResidueField x).pullbackSections V ⊤ s ≠ 0

theorem all_bases_free (B : Submodule K Γ(V,⊤)) (e : Basis (Fin 2) K B)
    (r : ∃ z : B, zeroFree V z.val) (x : X) :
    let f := X.fromSpecResidueField x
    f.pullbackSectionsLE V ⊤ ⊤ f.preimage_top.ge (e 0).val ≠ 0 ∨
    f.pullbackSectionsLE V ⊤ ⊤ f.preimage_top.ge (e 1).val ≠ 0 := by
  obtain ⟨z,h⟩ := r
  let f := X.fromSpecResidueField x
  change f.pullbackSectionsLE V _ _ _ _ ≠ 0 ∨ f.pullbackSectionsLE V _ _ _ _ ≠ 0
  by_contra! w
  apply h x
  rw [← f.pullbackSectionsLE_top]
  have u : z.val = e.repr z 0 • (e 0).val + e.repr z 1 • (e 1).val := by
    have k := e.sum_repr z
    rw [Fin.sum_univ_two] at k
    exact congrArg Subtype.val k.symm
  rw [u,map_add]
  change f.pullbackSectionsLE V _ _ _ (baseRingToGlobalSections K X _ • _) +
    f.pullbackSectionsLE V _ _ _ (baseRingToGlobalSections K X _ • _) = _
  rw [map_smulₛₗ,map_smulₛₗ,w.1,w.2,smul_zero,smul_zero]
  exact add_zero _
end

section
/-! A nonzero wedge at a single fibre suffices, with any basis of the literal kernel -/
variable [IsIntegral X] [IsProper (X ↘ Spec (.of K))]
  [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]

theorem basis_moves (V : X.Modules) (G : FiniteLocallyFreeSheaf.FixedRank X 2)
    (a : G.obj.obj = V) (B : Submodule K Γ(V,⊤)) (e : Basis (Fin 2) K B)
    (h : ∃ z : B, zeroFree V z.val)
    (x : X) (u : let f := X.fromSpecResidueField x
      ((Scheme.Modules.pullback f).obj V).exteriorPowerMk
        (R := (Spec (X.residueField x)).sheaf)
        (op (⊤ : (Spec (X.residueField x)).Opens))
        (fun i => f.pullbackSectionsLE V ⊤ ⊤ f.preimage_top.ge (e i).val) ≠ 0) :
    ∀ᶠ c : K in cofinite, zeroFree V ((e 0).val + c • (e 1).val) := by
  subst V
  have w (i : Fin 2) : (e i).val = Fin.cases (e 0).val (fun _ : Fin 1 => (e 1).val) i := by
    fin_cases i <;> rfl
  have z := actual_native_curve_basepoint_free_pencil K G (e 0).val (e 1).val
    (all_bases_free B e h) ⟨x,by simp only [← w]; exact u⟩
  filter_upwards [z] with c hc
  intro y m
  exact hc y (((X.fromSpecResidueField y).pullbackSectionsLE_top _ _).trans m)
end

section
/-! Every affine chart of the projected pencil has only finitely many bad members -/
variable [IsIntegral X] [IsProper (X ↘ Spec (.of K))]
  [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]

def genericMember (K : Type u) [Field K] [X.Over (Spec (.of K))]
    (I J : X.IdealSheafData) (p : V ⟶ W) : Prop :=
  ∀ e : Basis (Fin 2) K (kernelAt K I J p), ∀ᶠ c : K in cofinite,
    zeroFree (V ⊗ J.sheaf) ((e 0).val + c • (e 1).val)

theorem one_good_suffices (h : o ≫ (X ↘ Spec (.of K)) = 𝟙 _)
    (a : movingZeroRanks K I o.ker R.p) (s : containsGood K I o.ker R.p) :
    genericMember K I o.ker R.p := by
  let J := o.ker^1
  have t : movingZeroRanks K I J R.p := by simpa only [J,pow_one] using a
  have g : containsGood K I J R.p := by simpa only [J,pow_one] using s
  suffices genericMember K I J R.p by simpa only [J,pow_one] using this
  intro e
  let _ : J.subscheme.Over (Spec (.of K)) := ⟨J.subschemeι ≫ (X ↘ Spec (.of K))⟩
  let _ : J.subschemeι.IsOver (Spec (.of K)) := ⟨rfl⟩
  let W := R.E ⊗ J.sheaf
  let b := (restrictSections (K:=K) J.subschemeι W).comp (kernelAt K I J R.p).subtype
  have u : Function.Injective b := t.2.2.2.1
  have l := e.linearIndependent.map' b (LinearMap.ker_eq_bot.mpr u)
  obtain ⟨⟨V,w⟩,z⟩ := actual_native_first_ideal_residue_wedge K M R o h (fun i => (e i).val) l
  exact basis_moves W V w _ e g (o (closedPoint K)) z
end

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
