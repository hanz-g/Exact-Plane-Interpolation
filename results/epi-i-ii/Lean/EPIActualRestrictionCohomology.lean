import EPIActualStructureVanishing
import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Linear

/-! Restriction to an actual closed subscheme, in positive cohomological
degree. The displayed isomorphism acts by the adjunction unit followed
by the closed-immersion pushforward comparison. -/
namespace EPI.ActualNormalConnecting
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualSiteTensorSection EPI.ActualOpenDualFrame
open BiranII.NativeClosedLineDiagram BiranII.NativeIdealLineMultiplication
open BiranII.NativeClosedIdealLineExact
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable {X : Scheme.{u}}

theorem restriction_bijective (S : ShortComplex X.Modules) (h : S.ShortExact)
    (n : ℕ) (hn : Subsingleton (Cohomology S.X₁ n))
    (hp : Subsingleton (Cohomology S.X₁ (n+1))) :
    Function.Bijective (cohomologyMap S.g n) := by
  refine ⟨(injective_iff_map_eq_zero _).mpr ?_,cohomologyMap_surjective h n (n+1) rfl hp⟩
  intro z hz
  obtain ⟨w,rfl⟩ := (exact_cohomologyMap_cohomologyMap h n z).mp hz
  rw [hn.elim w 0,map_zero]

theorem positive_restriction (r : Acyclic X) (I : X.IdealSheafData) (M : X.Modules)
    (hM : HasNativeCofinalFrames M) (b : siteTensor M I.sheaf ≅ unitLine X) (n : ℕ) :
    Function.Bijective (cohomologyMap (nativePushPullLineUnit I.subschemeι M) (n+1)) := by
  obtain ⟨e,t⟩ := actual_native_closed_ideal_line_shortExact I M hM
  let S := ShortComplex.mk (nativeIdealLineMultiplication I M)
    (nativePushPullLineUnit I.subschemeι M) e
  exact restriction_bijective S t (n+1)
    ((Scheme.Modules.subsingleton_cohomology_congr b _).mpr (r n))
    ((Scheme.Modules.subsingleton_cohomology_congr b _).mpr (r (n+1)))

variable (k : Type u) [Field k] [X.Over (Spec (CommRingCat.of k))]

abbrev overClosed (I : X.IdealSheafData) : I.subscheme.Over (Spec (CommRingCat.of k)) :=
  ⟨I.subschemeι ≫ CategoryTheory.over X (Spec (CommRingCat.of k))⟩

abbrev restricted (I : X.IdealSheafData) (M : X.Modules) := (pullback I.subschemeι).obj M

def restriction (I : X.IdealSheafData) (M : X.Modules) (n : ℕ) :
    let _ := overClosed k I
    Cohomology M n →ₗ[k] Cohomology (restricted I M) n := by
  let _ := overClosed k I
  let _ : I.subschemeι.IsOver (Spec (CommRingCat.of k)) := ⟨rfl⟩
  let e := I.subschemeι.cohomologyPushforwardBaseLinearEquiv k (restricted I M) n
  exact e.toLinearMap.comp (cohomologyMapBaseLinear k X (nativePushPullLineUnit I.subschemeι M) n)

theorem bijective (r : Acyclic X) (I : X.IdealSheafData) (M : X.Modules)
    (hM : HasNativeCofinalFrames M) (b : siteTensor M I.sheaf ≅ unitLine X) (n : ℕ) :
    Function.Bijective (restriction k I M (n+1)) := by
  let _ := overClosed k I
  let _ : I.subschemeι.IsOver (Spec (CommRingCat.of k)) := ⟨rfl⟩
  let e := I.subschemeι.cohomologyPushforwardBaseLinearEquiv k (restricted I M) (n+1)
  have h : Function.Bijective
      (cohomologyMapBaseLinear k X (nativePushPullLineUnit I.subschemeι M) (n+1)) := by
    rw [coe_cohomologyMapBaseLinear]
    exact positive_restriction r I M hM b n
  exact e.bijective.comp h

end
end EPI.ActualNormalConnecting
