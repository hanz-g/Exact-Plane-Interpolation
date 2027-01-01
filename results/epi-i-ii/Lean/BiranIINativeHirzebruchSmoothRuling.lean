import BiranIINativeProjectiveBundleAffineChart
import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Projective
import TauCeti.AlgebraicGeometry.RelativeProj.Proper

/-! The genuine split rank-two bundle over the official projective
line, its native relative Proj, and actual smooth proper ruling.
The local bases are extracted from the actual finite locally free
module, then the verified coefficient-preserving chart comparison
is applied. No supplied affine charts. -/
namespace BiranII.NativeHirzebruchSmoothRuling
open AlgebraicGeometry CategoryTheory TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.ProjectiveBundles
open BiranII.NativeProjectiveBundleAffineChart
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

def nativeFixedRankQuasicoherent {P : Scheme.{u}} {r : ℕ}
    (E : FiniteLocallyFreeSheaf.FixedRank P r) : QuasicoherentSheaf P :=
  ⟨E.obj.obj, Scheme.Modules.isQuasicoherent_of_isFiniteLocallyFree E.obj.obj E.obj.property⟩

theorem actual_native_fixed_rank_two_projective_bundle_smooth
    {P : Scheme.{u}} (E : FiniteLocallyFreeSheaf.FixedRank P 2) :
    SmoothOfRelativeDimension 1
      (projectiveBundle.projection P (nativeFixedRankQuasicoherent E).obj) := by
  let F := nativeFixedRankQuasicoherent E
  let π := projectiveBundle.projection P F.obj
  let _ : HasRingHomProperty (@SmoothOfRelativeDimension.{u} 1)
      (RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 1)) := inferInstance
  let _ : IsZariskiLocalAtTarget (@SmoothOfRelativeDimension.{u} 1) := inferInstance
  change SmoothOfRelativeDimension 1 π
  apply IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict
    (P := @SmoothOfRelativeDimension.{u} 1)
  intro x
  obtain ⟨ι,hfin,hCard,V,hx,t,ht⟩ := E.obj.exists_bijective_linearCombination x
  let _ : Fintype ι := hfin
  obtain ⟨U,hU,hxU,hUV⟩ := exists_isAffineOpen_mem_and_subset hx
  let w : U ⟶ V := homOfLE hUV
  let q : (ι → Γ(P,U)) →ₗ[Γ(P,U)] Γ(E.obj.obj,U) :=
    Fintype.linearCombination Γ(P,U) (fun i => E.obj.obj.presheaf.map w.op (t i))
  let b : Module.Basis ι Γ(P,U) ((Scheme.Modules.sectionsFunctor U).obj F.obj) :=
    Module.Basis.ofEquivFun (LinearEquiv.ofBijective q (ht U w)).symm
  have hCard' : Nat.card ι - 1 = 1 := by
    rw [Nat.card_eq_fintype_card,hCard,E.rank_apply]
  obtain ⟨_e,_he,hSmooth⟩ := actual_native_projective_bundle_affine_chart F U hU b
  refine ⟨U,hxU,?_⟩
  exact hCard' ▸ hSmooth

def nativeHirzebruchTwist (k : Type u) [Field k] (h : ℕ) : InvertibleSheaf (projectiveLine k) :=
  ⟨Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin 2 → k)) (h : ℤ),
    inferInstance⟩

def nativeHirzebruchRankTwo (k : Type u) [Field k] (h : ℕ) :
    FiniteLocallyFreeSheaf.FixedRank (projectiveLine k) 2 :=
  ((InvertibleSheaf.toFixedRankOne (projectiveLine k)).obj
    (InvertibleSheaf.trivial (projectiveLine k))).biprod
    ((InvertibleSheaf.toFixedRankOne (projectiveLine k)).obj (nativeHirzebruchTwist k h))

abbrev nativeHirzebruchBundle (k : Type u) [Field k] (h : ℕ) :
    QuasicoherentSheaf (projectiveLine k) :=
  nativeFixedRankQuasicoherent (nativeHirzebruchRankTwo k h)

abbrev nativeHirzebruchSurface (k : Type u) [Field k] (h : ℕ) : Scheme.{u} :=
  projectiveBundle (projectiveLine k) (nativeHirzebruchBundle k h).obj

abbrev nativeHirzebruchRuling (k : Type u) [Field k] (h : ℕ) :
    nativeHirzebruchSurface k h ⟶ projectiveLine k :=
  projectiveBundle.projection (projectiveLine k) (nativeHirzebruchBundle k h).obj

theorem actual_native_hirzebruch_smooth_proper_ruling (k : Type u) [Field k] (h : ℕ) :
    SmoothOfRelativeDimension 1 (nativeHirzebruchRuling k h) ∧
      IsProper (nativeHirzebruchRuling k h) ∧
      SmoothOfRelativeDimension 2
        (nativeHirzebruchRuling k h ≫ (projectiveLine k ↘ Spec (.of k))) ∧
      IsProper (nativeHirzebruchRuling k h ≫ (projectiveLine k ↘ Spec (.of k))) := by
  let E := nativeHirzebruchRankTwo k h
  let F := nativeHirzebruchBundle k h
  let π := nativeHirzebruchRuling k h
  let p : projectiveLine k ⟶ Spec (.of k) := projectiveLine k ↘ Spec (.of k)
  let _ : F.obj.IsFinitePresentation := E.obj.property.2
  let _ : F.obj.IsFiniteType := inferInstance
  let _ : SmoothOfRelativeDimension 1 π :=
    actual_native_fixed_rank_two_projective_bundle_smooth E
  let _ : IsProper π := by
    change IsProper (((gradedSymmetricAlgebra (projectiveLine k)).obj F).obj.relativeProjToBase)
    exact isProper_relativeProjToBase_gradedSymmetricAlgebra F
  let _ : SmoothOfRelativeDimension 1 p :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (projectiveLine k ↘ Spec (.of k)))
  let _ : IsProper p := inferInstanceAs (IsProper (projectiveLine k ↘ Spec (.of k)))
  change SmoothOfRelativeDimension 1 π ∧ IsProper π ∧
    SmoothOfRelativeDimension 2 (π ≫ p) ∧ IsProper (π ≫ p)
  exact ⟨inferInstance,inferInstance,inferInstanceAs (SmoothOfRelativeDimension (1+1) (π ≫ p)),
    inferInstance⟩

end
end BiranII.NativeHirzebruchSmoothRuling
