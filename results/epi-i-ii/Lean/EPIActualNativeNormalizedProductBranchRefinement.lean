import EPIActualNativeNormalizedProductOverlapData
import EPIActualNativeComparedSignedPhysicalPairData

/-! Once the true native ratio and the true canonical horizontal
frame have been identified on a smaller physical common open, obtain
the exact two target branch transition coefficients. This is a
consumer of those actual readbacks, not their construction. -/
noncomputable section
namespace EPI.ActualNativeProductFrameReplacement
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules EPI.ActualOpenDualFrame
open EPI.ActualSignedProjPulledFrames
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf
variable {X : Scheme.{u}} {A B : X.Modules} {H T : X.Opens} {q : ℕ}

theorem NativeNormalizedProductOverlapData.horizontalRefinedTransition
    (D : NativeNormalizedProductOverlapData A B H q) (l : T ≤ H) (n : ℤ)
    (P : NativeSignedPhysicalPairData A T n)
    (hz : (X.homOfLE l).appTop D.ratio = (↑(P.coordinate^(2 : ℤ)) : Γ(T.toScheme,⊤))) :
    (D.upperRefinedFrame l P.upperFrame).hom =
      (O T.toScheme).globalSectionsSmul (↑(P.coordinate^(n+2*(q : ℤ))) : Γ(T.toScheme,⊤)) ≫
        (D.lowerRefinedFrame l P.lowerFrame).hom := by
  let y := P.coordinate
  let R := Γ(T.toScheme,⊤)
  have hp : (↑(y^(2 : ℤ)) : R)^q = (↑(y^(2*(q : ℤ))) : R) := by
    rw [zpow_mul,zpow_natCast,Units.val_pow_eq_pow_val]
  have hzy : ((X.homOfLE l).appTop D.ratio)^q = (↑(y^(2*(q : ℤ))) : R) :=
    (congrArg (fun a : R => a^q) hz).trans hp
  have hsc : ((X.homOfLE l).appTop D.ratio)^q * (↑(y^n) : R) =
      (↑(y^(n+2*(q : ℤ))) : R) := calc
    _ = (↑(y^(2*(q : ℤ))) : R) * (↑(y^n) : R) := congrArg (fun a : R => a*(↑(y^n) : R)) hzy
    _ = _ := by rw [mul_comm, ← Units.val_mul, ← zpow_add]
  exact (D.refinedTransition l P.lowerFrame P.upperFrame _ P.transition).trans
    (congrArg (fun a : R => (O T.toScheme).globalSectionsSmul a ≫
      (D.lowerRefinedFrame l P.lowerFrame).hom) hsc)

theorem NativeNormalizedProductOverlapData.verticalRefinedTransition
    (D : NativeNormalizedProductOverlapData A B H q) (l : T ≤ H)
    (c : O T.toScheme ≅ A.restrict T.ι) (z : Γ(T.toScheme,⊤))
    (hz : (X.homOfLE l).appTop D.ratio = z) :
    (D.upperRefinedFrame l c).hom =
      (O T.toScheme).globalSectionsSmul (z^q) ≫ (D.lowerRefinedFrame l c).hom := by
  have hc : c.hom = (O T.toScheme).globalSectionsSmul (1 : Γ(T.toScheme,⊤)) ≫ c.hom :=
    ((congrArg (fun g => g ≫ c.hom) (globalSectionsSmul_one (O T.toScheme))).trans
      (Category.id_comp _)).symm
  have h := D.refinedTransition l c c 1 hc
  rw [hz,mul_one] at h
  exact h

end EPI.ActualNativeProductFrameReplacement
