import BiranIINativeTwoCartierFibreConvexity
import BiranIINativeProjectiveLineRulingFibres
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.TensorProduct

/-! Lemma 10.4, the genuine all-integer fibre twists of one fixed
actual line on the same ruled surface. The Picard-class equality
and the two native Cartier-ideal tensors identify the adjacent
actual modules, so the verified restriction-kernel convexity
applies to precisely these sections. -/
namespace BiranII.NativeRulingFibreTwistedConvexity
open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open EPI.ActualOpenDualFrame EPI.ActualSiteTensorSection
open BiranII.NativeIsoGroundGlobalSections
open BiranII.NativeTwoCartierFibreConvexity BiranII.NativeProjectiveLineRulingFibres
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

def nativeRulingBaseTwist (k : Type u) [Field k] (d : ℤ) :
    InvertibleSheaf (projectiveLine k) :=
  ⟨Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin 2 → k)) d,
    inferInstance⟩

def nativeRulingFibreTwistedLine (k : Type u) [Field k] {X : Scheme.{u}}
    (f : X ⟶ projectiveLine k) (L : InvertibleSheaf X) (d : ℤ) : InvertibleSheaf X :=
  InvertibleSheaf.tensorProduct L ((InvertibleSheaf.pullback f).obj (nativeRulingBaseTwist k d))

theorem actual_native_ruling_fibre_twisted_class
    (k : Type u) [Field k] {X : Scheme.{u}}
    (f : X ⟶ projectiveLine k) (L : InvertibleSheaf X) (d : ℤ) :
    mk (nativeRulingFibreTwistedLine k f L d) =
      mk L * (LineBundleClass.pullback f (mk (nativeRulingBaseTwist k 1)))^d := by
  change mk (InvertibleSheaf.tensorProduct L
    ((InvertibleSheaf.pullback f).obj (nativeRulingBaseTwist k d))) = _
  have h : mk (nativeRulingBaseTwist k d) = mk (nativeRulingBaseTwist k 1)^d :=
    projectiveLine.lineBundleClass_twistingSheaf_eq_zpow k d
  rw [mk_tensorProduct,← pullback_mk,h,pullback_zpow]

theorem actual_native_ruling_fibre_twisted_sections_convex
    (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    [IsProper (X ↘ Spec (.of k))] [IsIntegral X]
    (f : X ⟶ projectiveLine k) [IsDominant f]
    (L : InvertibleSheaf X) (y : ℤ) :
    let M : ℤ → InvertibleSheaf X := nativeRulingFibreTwistedLine k f L
    2 * Module.finrank k Γ((M (y+1)).obj,⊤) ≤
      Module.finrank k Γ((M y).obj,⊤) + Module.finrank k Γ((M (y+2)).obj,⊤) := by
  intro M
  let F := LineBundleClass.pullback f (mk (nativeRulingBaseTwist k 1))
  let I := (nativeRulingZeroSection k).ker.comap f
  let J := (projectiveLine.infinitySection k).ker.comap f
  let M₂ := M (y+2)
  obtain ⟨hI,hJ,hDisj,⟨eI⟩,_eJ,⟨eF⟩⟩ :=
    actual_native_projective_line_two_ruling_fibres k f
  have hClass (d : ℤ) : mk (M d) = mk L * F^d :=
    actual_native_ruling_fibre_twisted_class k f L d
  have hM₂Class : mk M₂ = mk L * F^(y+2) := hClass (y+2)
  have hTw : mk (nativeRulingBaseTwist k (-1)) =
      mk (nativeRulingBaseTwist k 1)^(-1:ℤ) :=
    projectiveLine.lineBundleClass_twistingSheaf_eq_zpow k (-1)
  have hIClass : mk hI.toInvertibleSheaf = F^(-1:ℤ) := by
    calc
      mk hI.toInvertibleSheaf =
        mk ((InvertibleSheaf.pullback f).obj (nativeRulingBaseTwist k (-1))) :=
        mk_eq_mk_iff.mpr ⟨eqToIso hI.toInvertibleSheaf_obj ≪≫ eI.symm⟩
      _ = LineBundleClass.pullback f (mk (nativeRulingBaseTwist k (-1))) :=
        (pullback_mk f (nativeRulingBaseTwist k (-1))).symm
      _ = F^(-1:ℤ) := by
        change LineBundleClass.pullback f (mk (nativeRulingBaseTwist k (-1))) =
          (LineBundleClass.pullback f (mk (nativeRulingBaseTwist k 1)))^(-1:ℤ)
        rw [hTw,pullback_zpow]
  let hII := TauCeti.isEffectiveCartier_mul hI hI
  have hIIClass : mk hII.toInvertibleSheaf = F^(-2:ℤ) := by
    calc
      mk hII.toInvertibleSheaf = F^(-1:ℤ) * F^(-1:ℤ) := by
        change mk (TauCeti.isEffectiveCartier_mul hI hI).toInvertibleSheaf = _
        rw [mk_toInvertibleSheaf_mul hI hI,hIClass]
      _ = F^(-2:ℤ) := (zpow_add F (-1) (-1)).symm
  have hC₁ : mk (InvertibleSheaf.tensorProduct M₂ hI.toInvertibleSheaf) =
      mk (M (y+1)) := by
    rw [mk_tensorProduct,hM₂Class,hIClass,mul_assoc,← zpow_add,
      show y+2+(-1:ℤ) = y+1 by omega,hClass (y+1)]
  have hC₀ : mk (InvertibleSheaf.tensorProduct M₂ hII.toInvertibleSheaf) =
      mk (M y) := by
    rw [mk_tensorProduct,hM₂Class,hIIClass,mul_assoc,← zpow_add,
      show y+2+(-2:ℤ) = y by omega,hClass y]
  obtain ⟨e₁⟩ := mk_eq_mk_iff.mp hC₁
  obtain ⟨e₀⟩ := mk_eq_mk_iff.mp hC₀
  let E₁ : siteTensor M₂.obj I.sheaf ≅ (M (y+1)).obj := e₁
  let E₀ : siteTensor M₂.obj (I*I).sheaf ≅ (M y).obj := e₀
  have hRank₁ : Module.finrank k Γ(siteTensor M₂.obj I.sheaf,⊤) =
      Module.finrank k Γ((M (y+1)).obj,⊤) :=
    (nativeActualModuleIsoGroundSections k E₁).finrank_eq
  have hRank₀ : Module.finrank k Γ(siteTensor M₂.obj (I*I).sheaf,⊤) =
      Module.finrank k Γ((M y).obj,⊤) :=
    (nativeActualModuleIsoGroundSections k E₀).finrank_eq
  have hFrame : HasNativeCofinalFrames M₂.obj := by
    obtain ⟨ι,W,hW,e⟩ := (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_iff_exists_isOpenCover
      (X := X) (M := M₂.obj)).mp M₂.property
    intro U x hx
    have hmem : x ∈ ⨆ i, W i := hW.iSup_eq_top.ge (Opens.mem_top x)
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp hmem
    obtain ⟨eᵢ⟩ := e i
    exact ⟨W i ⊓ U,inf_le_right,⟨hi,hx⟩,
      ⟨restrictNativeFrame M₂.obj (homOfLE inf_le_left) eᵢ⟩⟩
  have hConv : 2 * Module.finrank k Γ(siteTensor M₂.obj I.sheaf,⊤) ≤
      Module.finrank k Γ(M₂.obj,⊤) + Module.finrank k Γ(siteTensor M₂.obj (I*I).sheaf,⊤) :=
    actual_native_two_equivalent_cartier_fibres_convex k I J hI hJ hDisj eF M₂.obj hFrame
  rw [hRank₁,hRank₀] at hConv
  exact hConv.trans_eq (Nat.add_comm _ _)

end
end BiranII.NativeRulingFibreTwistedConvexity
