import BiranIIOriginalSecondSelectedCentralVerticalRestriction
import BiranIINativeSelectedAttachingDefectComparison
import BiranIINativeCentralMultiSeam

/-! Actual central seam dimension and signed codim from the TRUE
native closed-adjunction square. Only the actual upper H⁰↔jet kernel
and original Defect are needed: no second b,w witness alignment. β
dimension follows from exact rank-nullity on the same true L. No finite
strict-surface or derived H¹ claim. -/
namespace BiranII.NativeCentralVerticalJetNumbers
open AlgebraicGeometry CategoryTheory Scheme.Modules
open BiranII.NativeClosedLineDiagram BiranII.NativePushforwardGlobalSectionsCokernel
open BiranII.NativeSelectedAttachingRestrictionKernel
open BiranII.NativeSelectedAttachingKernelComparison BiranII.NativeSelectedAttachingTargetComparison
open BiranII.NativeSelectedAttachingDefectComparison BiranII.NativeCanonicalBetaJetComparison
open BiranII.NativeSelectedClosedLineLinearEqualizer BiranII.NativeCentralMultiSeam
open BiranII.OriginalSecondSelectedCentralVerticalRestriction
open BiranII.NativeLinearKernelCokernelSquare EPILinearEquivCokernelOfSquare
open BiranII.WeightedRestrictionRankFromJetEquivalences
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
noncomputable section
universe u v
variable (k : Type u) [Field k]
local notation "GP" => (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k)

theorem actual_native_central_vertical_jet_numbers
    {X B E : Scheme.{u}} (rX : X ⟶ Spec (CommRingCat.of k))
    (rB : B ⟶ Spec (CommRingCat.of k)) (b : B ⟶ E) (w : E ⟶ Proj GP)
    (I J : X.IdealSheafData) (D H : B.IdealSheafData)
    (M : X.Modules) (L : B.Modules)
    {ι : Type v} (s : Finset ι) (coords : ι → k × k) (n : ι → ℕ) (d : ℕ) (P : Prop)
    (hSquare : ActualCentralVerticalRestrictionSquare k rX rB I J D M L)
    (hUpper : let _ : B.Over (Spec (CommRingCat.of k)) := ⟨rB⟩
      Nonempty (Γ(L,⊤) ≃ₗ[k] LinearMap.ker
        (BiranII.atSites (fun a : s => n a.val) (fun a : s => coords a.val) (d+1))))
    (hDefect : NativeAttachingJetDefectComparison k rB b w H D L s coords n d P) :
    let _ : X.Over (Spec (CommRingCat.of k)) := ⟨rX⟩
    let _ : B.Over (Spec (CommRingCat.of k)) := ⟨rB⟩
    let Lminus := sameNativeWeightedDegree k b w H ((d : ℤ)-1)
    let f := nativeActualGroundSectionsMap k (actualClosedLineRestriction (show J ≤ I ⊔ J from le_sup_right) M)
    let W := Γ(nativePushPullLine (I ⊔ J).subschemeι M,⊤)
    Module.Finite k Γ(nativePushPullLine J.subschemeι M,⊤) ∧
    Module.Finite k W ∧
    Module.finrank k W = d+1 ∧
    (0 < d → Nonempty (LinearMap.ker f ≃ₗ[k] LinearMap.ker
      (BiranII.atSites (fun a : s => n a.val) (fun a : s => coords a.val) d))) ∧
    (d = 0 → Subsingleton (LinearMap.ker f)) ∧
    (Module.finrank k (W ⧸ LinearMap.range f) : ℤ) =
      (BiranII.jetLength (fun a : s => n a.val) : ℤ) - BiranII.tri d +
      Module.finrank k Γ(Lminus,⊤) -
      Module.finrank k (BiranII.Targets k (fun a : s => n a.val) ⧸
        LinearMap.range (BiranII.atSites (fun a : s => n a.val) (fun a : s => coords a.val) (d+1))) ∧
    Module.finrank k (LinearMap.ker f) = Module.finrank k Γ(Lminus,⊤) ∧
    (BiranII.codim (LinearMap.range f) : ℤ) =
      (BiranII.jetLength (fun a : s => n a.val) : ℤ) - BiranII.tri d +
      Module.finrank k Γ(Lminus,⊤) -
      Module.finrank k (BiranII.Targets k (fun a : s => n a.val) ⧸
        LinearMap.range (BiranII.atSites (fun a : s => n a.val) (fun a : s => coords a.val) (d+1))) := by
  intro overX overB Lminus f W
  let _ : X.Over (Spec (CommRingCat.of k)) := overX
  let _ : B.Over (Spec (CommRingCat.of k)) := overB
  unfold ActualCentralVerticalRestrictionSquare at hSquare
  obtain ⟨eSource,eTarget,hSquareApply⟩ := hSquare
  let g := nativeActualGroundSectionsMap k (nativePushPullLineUnit D.subschemeι L)
  have hSq : ∀ a, eTarget (f a) = g (eSource a) := hSquareApply
  let eKer := nativeLinearKernelEquivOfSquare f g eSource eTarget hSq
  let eCoker := linearCokernelEquivOfSquare f g eSource eTarget hSq
  obtain ⟨ePos⟩ := hUpper
  let _ : Module.Finite k Γ(L,⊤) := Module.Finite.of_injective ePos.toLinearMap ePos.injective
  have hSource : Module.Finite k Γ(nativePushPullLine J.subschemeι M,⊤) :=
    Module.Finite.of_injective (eSource.trans ePos).toLinearMap (eSource.trans ePos).injective
  unfold NativeAttachingJetDefectComparison at hDefect
  obtain ⟨_hAmbient,hNegKer,hNegZeroKer,hRank,hTarget,hCodim⟩ := hDefect
  have hBetaDim : Module.finrank k (LinearMap.ker f) = Module.finrank k Γ(Lminus,⊤) := by
    let T := BiranII.jetLength (fun a : s => n a.val)
    let C := Module.finrank k (BiranII.Targets k (fun a : s => n a.val) ⧸
      LinearMap.range (BiranII.atSites (fun a : s => n a.val) (fun a : s => coords a.val) (d+1)))
    have hRank' : Module.finrank k (LinearMap.range g) + Module.finrank k Γ(Lminus,⊤) + T =
        BiranII.tri (d+1) + C := hRank
    have hV : Module.finrank k Γ(L,⊤) + T = BiranII.tri (d+1) + C := by
      rw [ePos.finrank_eq]
      exact marked_jet_kernel_length_eq_columns_cokernel
        (fun a : s => n a.val) (fun a : s => coords a.val) (d+1)
    have hK : Module.finrank k (LinearMap.range g) + Module.finrank k (LinearMap.ker g) + T =
        BiranII.tri (d+1) + C := by
      rw [g.finrank_range_add_finrank_ker]
      exact hV
    exact eKer.finrank_eq.trans (Nat.add_left_cancel (Nat.add_right_cancel (hK.trans hRank'.symm)))
  have hW : Module.finrank k W = d+1 := eTarget.finrank_eq.trans hTarget
  have hWpos : 0 < Module.finrank k W := by
    rw [hW]
    exact Nat.succ_pos d
  let hFiniteW : Module.Finite k W := Module.finite_of_finrank_pos hWpos
  let _ : Module.Finite k W := hFiniteW
  have hCodimEq : BiranII.codim (LinearMap.range f) =
      Module.finrank k (W ⧸ LinearMap.range f) := by
    change Module.finrank k W - Module.finrank k (LinearMap.range f) =
      Module.finrank k (W ⧸ LinearMap.range f)
    exact Nat.sub_eq_of_eq_add ((LinearMap.range f).finrank_quotient_add_finrank).symm
  have hQ : (Module.finrank k (W ⧸ LinearMap.range f) : ℤ) =
      (BiranII.jetLength (fun a : s => n a.val) : ℤ) - BiranII.tri d +
      Module.finrank k Γ(Lminus,⊤) -
      Module.finrank k (BiranII.Targets k (fun a : s => n a.val) ⧸
        LinearMap.range (BiranII.atSites (fun a : s => n a.val) (fun a : s => coords a.val) (d+1))) :=
    (congrArg (fun n : ℕ => (n : ℤ)) eCoker.finrank_eq).trans hCodim
  refine ⟨hSource,hFiniteW,hW,?_,?_,hQ,hBetaDim,
    (congrArg (fun n : ℕ => (n : ℤ)) hCodimEq).trans hQ⟩
  · intro hd
    obtain ⟨e⟩ := hNegKer hd
    exact ⟨eKer.trans e⟩
  · intro hd
    let _ : Subsingleton (LinearMap.ker g) := hNegZeroKer hd
    exact ⟨fun x y => eKer.injective (Subsingleton.elim (eKer x) (eKer y))⟩

end
end BiranII.NativeCentralVerticalJetNumbers
