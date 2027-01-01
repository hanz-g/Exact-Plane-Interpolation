import EPIActualNativePullbackSections
import EPIProjSignedActualOrderedRatioUnit

/-! The native pulled sections of two original signed Proj generators on
one genuine smaller open have the pulled ordered-ratio scalar. This holds
for any fixed scheme arrow, without assuming coordinates for that arrow. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules EPI.ActualNativePullbackSections
open EPI.ProjSignedHomogeneousShift
open scoped AlgebraicGeometry
set_option autoImplicit false

namespace EPI.ActualNativePullbackSections
universe u v

theorem actual_native_pull_section_LE_smul {X Y : Scheme.{u}}
    (p : X ⟶ Y) (M : Y.Modules) (V : Y.Opens) (W : X.Opens)
    (hW : W ≤ p ⁻¹ᵁ V) (a : Γ(Y,V)) (s : Γ(M,V)) :
    actualNativePullSectionLE p M V W hW (a • s) =
      p.appLE V W hW a • actualNativePullSectionLE p M V W hW s := by
  let T := (pullback p).obj M
  let j : W ⟶ p ⁻¹ᵁ V := homOfLE hW
  let z := actualNativePullSection p M V s
  have hs : actualNativePullSection p M V (a • s) = p.app V a • z :=
    actualNativePullSection_mul p M V a s
  exact (congrArg (T.presheaf.map j.op).hom hs).trans (T.map_smul j (p.app V a) z)

variable {A : Type u} {σ : Type v} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (G : ℕ → σ) [GradedRing G]

theorem actual_native_pull_signed_Proj_generator_LE_ratio {X : Scheme.{u}}
    (p : X ⟶ Proj G) (n : ℤ) {f g : A} (hf : f ∈ G 1) (hg : g ∈ G 1)
    (V : (Proj G).Opens) (hF : V ≤ Proj.basicOpen G f) (hG : V ≤ Proj.basicOpen G g)
    (W : X.Opens) (hW : W ≤ p ⁻¹ᵁ V) :
    actualNativePullSectionLE p (Proj.twistingSheaf G n) (Proj.basicOpen G g) W
        (hW.trans (p.preimage_mono hG))
        (Proj.twistingSheaf.epiThinChartGenerator n g hg (Proj.basicOpen G g) le_rfl) =
      p.appLE V W hW (↑(signedOrderedRatioUnit G hf hg V hF hG ^ n) : Γ(Proj G,V)) •
        actualNativePullSectionLE p (Proj.twistingSheaf G n) (Proj.basicOpen G f) W
          (hW.trans (p.preimage_mono hF))
          (Proj.twistingSheaf.epiThinChartGenerator n f hf (Proj.basicOpen G f) le_rfl) := by
  let M : (Proj G).Modules := Proj.twistingSheaf G n
  let s := Proj.twistingSheaf.epiThinChartGenerator n f hf (Proj.basicOpen G f) le_rfl
  let t := Proj.twistingSheaf.epiThinChartGenerator n g hg (Proj.basicOpen G g) le_rfl
  let sV := Proj.twistingSheaf.epiThinChartGenerator n f hf V hF
  let tV := Proj.twistingSheaf.epiThinChartGenerator n g hg V hG
  let F := signedOrderedRatioUnit G hf hg V hF hG
  let r : Γ(Proj G,V) := ↑(F^n)
  have hFs : M.presheaf.map (homOfLE hF).op s = sV :=
    Proj.twistingSheaf.res_epiThinChartGenerator n f hf (Proj.basicOpen G f) le_rfl (homOfLE hF)
  have hGt : M.presheaf.map (homOfLE hG).op t = tV :=
    Proj.twistingSheaf.res_epiThinChartGenerator n g hg (Proj.basicOpen G g) le_rfl (homOfLE hG)
  have hLs := (actualNativePullSectionLE_restrict_target p M hF W hW s).symm.trans
    (congrArg (actualNativePullSectionLE p M V W hW) hFs)
  have hLt := (actualNativePullSectionLE_restrict_target p M hG W hW t).symm.trans
    (congrArg (actualNativePullSectionLE p M V W hW) hGt)
  have hT : tV = r • sV :=
    signedNativeChartGenerator_transition_by_actual_unit G hf hg V hF hG F rfl rfl n
  exact hLt.trans ((congrArg (actualNativePullSectionLE p M V W hW) hT).trans
    ((actual_native_pull_section_LE_smul p M V W hW r sV).trans
      (congrArg (p.appLE V W hW r • ·) hLs.symm)))

end EPI.ActualNativePullbackSections
