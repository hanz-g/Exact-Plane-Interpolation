import BiranIINativeHirzebruchSmoothRuling
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricAlgebra
import TauCeti.AlgebraicGeometry.Morphisms.Dominant
import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme

/-! The actual Hirzebruch surface is integral. A nonempty base chart
with a genuine local basis yields an integral symmetric-algebra
Proj chart. Smoothness makes the ruling open, hence that chart has
dense range. Absolute smoothness gives regularity and reducedness.
No irreducible, normal, dominant or surjective ruling is assumed. -/
namespace BiranII.NativeHirzebruchIntegralRuling
open AlgebraicGeometry CategoryTheory TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.ProjectiveBundles
open BiranII.NativeHirzebruchSmoothRuling BiranII.NativeProjectiveBundleAffineChart
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_hirzebruch_integral_ruling (k : Type u) [Field k] (h : ℕ) :
    IsIntegral (nativeHirzebruchSurface k h) ∧
      IsRegular (nativeHirzebruchSurface k h) ∧
      IsDominant (nativeHirzebruchRuling k h) ∧
      Surjective (nativeHirzebruchRuling k h) := by
  let P := projectiveLine k
  let E := nativeHirzebruchRankTwo k h
  let F := nativeHirzebruchBundle k h
  let X := nativeHirzebruchSurface k h
  let π : X ⟶ P := nativeHirzebruchRuling k h
  let p : P ⟶ Spec (.of k) := P ↘ Spec (.of k)
  change IsIntegral X ∧ IsRegular X ∧ IsDominant π ∧ Surjective π
  obtain ⟨hπ,hProper,hAbsolute,_hProperAbsolute⟩ :=
    actual_native_hirzebruch_smooth_proper_ruling k h
  let _ : SmoothOfRelativeDimension 1 π := hπ
  let _ : IsProper π := hProper
  let _ : SmoothOfRelativeDimension 2 (π ≫ p) := hAbsolute
  let _ : Smooth π := SmoothOfRelativeDimension.smooth 1 π
  let _ : Smooth (π ≫ p) := SmoothOfRelativeDimension.smooth 2 (π ≫ p)
  let _ : UniversallyOpen π := UniversallyOpen.of_flat π
  let _ : IsIntegral P := inferInstanceAs (IsIntegral (projectiveLine k))
  let x : P := Classical.choice (inferInstance : Nonempty P)
  obtain ⟨ι,hfin,hCard,W,hx,t,ht⟩ := E.obj.exists_bijective_linearCombination x
  let _ : Fintype ι := hfin
  obtain ⟨U,hU,hxU,hUW⟩ := exists_isAffineOpen_mem_and_subset hx
  let _ : Nonempty U := ⟨⟨x,hxU⟩⟩
  let w : U ⟶ W := homOfLE hUW
  let R := Γ(P,U)
  let V := (Scheme.Modules.sectionsFunctor U).obj F.obj
  let q : (ι → R) →ₗ[R] Γ(E.obj.obj,U) :=
    Fintype.linearCombination R (fun i => E.obj.obj.presheaf.map w.op (t i))
  let b : Module.Basis ι R V :=
    Module.Basis.ofEquivFun (LinearEquiv.ofBijective q (ht U w)).symm
  have hCard' : Fintype.card ι = 2 := by rw [hCard,E.rank_apply]
  have hι : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  let _ : IsDomain R := inferInstanceAs (IsDomain Γ(P,U))
  let _ : Module.Free R V := Module.Free.of_basis b
  let i := Classical.choice hι
  let _ : Nontrivial V := ⟨⟨b i,0,b.ne_zero i⟩⟩
  let A := ((gradedSymmetricAlgebra P).obj F).obj
  let G := TauCeti.SymmetricAlgebra.homogeneousSubmodule R V
  obtain ⟨e,_hOver,_hSmooth⟩ := actual_native_projective_bundle_affine_chart F U hU b
  let C := Proj (A.gradedSectionsGrading U)
  let _ : IsIntegral (Proj G) :=
    TauCeti.SymmetricAlgebra.instIsIntegralProj R V
  let _ : IsIntegral C := IsIntegral.of_isIso e.inv
  let j : C ⟶ X := A.relativeProjCover.f ⟨U,hU⟩
  let _ : IsOpenImmersion j :=
    A.isOpenImmersion_relativeProjCover_f ⟨U,hU⟩
  have hPre : Dense ((π ⁻¹ᵁ U : X.Opens) : Set X) :=
    (U.isOpen.dense ⟨x,hxU⟩).preimage π.isOpenMap
  have hChartRange : π ⁻¹ᵁ U = j.opensRange :=
    A.relativeProjToBase_preimage ⟨U,hU⟩
  have hDense : DenseRange j := by
    change Dense (Set.range j)
    have hRange := congrArg (fun W : X.Opens => (W : Set X)) hChartRange
    change ((π ⁻¹ᵁ U : X.Opens) : Set X) = Set.range j at hRange
    exact hRange ▸ hPre
  let _ : IsDominant j := ⟨hDense⟩
  let _ : IrreducibleSpace X := j.irreducibleSpace_of_isDominant
  let _ : IsRegular X := IsRegular.of_smooth (π ≫ p)
  let _ : IsReduced X := inferInstance
  let _ : IsIntegral X := isIntegral_of_irreducibleSpace_of_isReduced X
  let _ : IsDominant π := π.isDominant_of_isOpenMap π.isOpenMap
  exact ⟨inferInstance,inferInstance,inferInstance,inferInstance⟩

end
end BiranII.NativeHirzebruchIntegralRuling
