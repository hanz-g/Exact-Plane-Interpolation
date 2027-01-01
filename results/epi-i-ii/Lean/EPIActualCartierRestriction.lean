import EPIActualRestrictionCohomology
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.ZeroLocus

/-! The nonzero section cuts out an actual effective Cartier divisor.
For this particular divisor the isomorphism in positive cohomology is
the restriction map, with no choice of a basis in either space. -/
namespace EPI.ActualNormalConnecting
open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualSiteTensorSection EPI.ActualOpenDualFrame
open TauCeti.AlgebraicGeometry (InvertibleSheaf LineBundleClass)
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable {X : Scheme.{u}} {M : X.Modules}

def bundle (M : X.Modules) (hM : HasNativeCofinalFrames M) : InvertibleSheaf X := by
  refine ⟨M,TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_iff_exists_isOpenCover.mpr ?_⟩
  choose W _ hx e using fun x : X => hM ⊤ x (Opens.mem_top x)
  exact ⟨X,W,IsOpenCover.mk (top_unique fun x _ => Opens.mem_iSup.mpr ⟨x,hx x⟩),e⟩

def cut (hM : HasNativeCofinalFrames M) (s : Γ(M,⊤)) : X.IdealSheafData :=
  (bundle M hM).zeroIdealSheaf s

variable [IsIntegral X]

theorem divisor (hM : HasNativeCofinalFrames M) {s : Γ(M,⊤)} (hs : s ≠ 0) :
    (cut hM s).IsEffectiveCartier ∧ Nonempty (siteTensor M (cut hM s).sheaf ≅ unitLine X) := by
  let L := bundle M hM
  let t : Γ(L.obj,⊤) := s
  have j : t ≠ 0 := hs
  have h := L.isEffectiveCartier_zeroIdealSheaf j
  have e : LineBundleClass.mk (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct L
      h.toInvertibleSheaf) = 1 := by
    rw [TauCeti.AlgebraicGeometry.LineBundleClass.mk_tensorProduct,
      L.mk_toInvertibleSheaf_zeroIdealSheaf j,mul_inv_cancel]
  exact ⟨h,TauCeti.AlgebraicGeometry.LineBundleClass.mk_eq_one_iff.mp e⟩

theorem normal_restriction (k : Type u) [Field k] [X.Over (Spec (CommRingCat.of k))]
    (r : Acyclic X) (hM : HasNativeCofinalFrames M) {s : Γ(M,⊤)} (hs : s ≠ 0) (n : ℕ) :
    Function.Bijective (restriction k (cut hM s) M (n+1)) := by
  obtain ⟨b⟩ := (divisor hM hs).2
  exact bijective k r (cut hM s) M hM b n

end
end EPI.ActualNormalConnecting
