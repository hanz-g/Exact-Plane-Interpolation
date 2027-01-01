import EPIActualCartierRestriction

/-! The quotient line on the zero scheme of a rigid section has no
sections. The statement is on the closed scheme, not just its image
in the ambient group. -/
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
variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of k))]

theorem rigid_quotient (S : ShortComplex X.Modules) (t : S.ShortExact)
    (h : Module.finrank k Γ(S.X₂,⊤) = 1) (m : Nontrivial (Cohomology S.X₁ 0))
    (v : Subsingleton (Cohomology S.X₁ 1)) :
    Subsingleton (Cohomology S.X₃ 0) := by
  let f := cohomologyMapBaseLinear k X S.f 0
  have hdim : Module.finrank k (Cohomology S.X₂ 0) = 1 :=
    (cohomologyZeroBaseLinearEquiv k X S.X₂).finrank_eq.trans h
  have inj : Function.Injective f := by
    unfold f
    rw [coe_cohomologyMapBaseLinear]
    let _ : Mono S.f := t.mono_f
    exact cohomologyMap_injective S.f
  have onto : Function.Surjective (cohomologyMap S.f 0) := by
    rw [← coe_cohomologyMapBaseLinear k X]
    obtain ⟨a,b,n⟩ := m
    exact surjective_of_ne_zero_of_finrank_eq_one hdim fun r =>
      n (inj (by unfold f; rw [r]; rfl))
  have hz (x : Cohomology S.X₃ 0) : x = 0 := by
    obtain ⟨a,rfl⟩ := cohomologyMap_surjective t 0 1 rfl v x
    exact (exact_cohomologyMap_cohomologyMap t 0 a).mpr (onto a)
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

theorem normal_zero [IsIntegral X] (r : Acyclic X) (M : X.Modules)
    (hM : HasNativeCofinalFrames M) (h : Module.finrank k Γ(M,⊤) = 1)
    {s : Γ(M,⊤)} (hs : s ≠ 0) :
    Subsingleton (Cohomology (restricted (cut hM s) M) 0) := by
  let I := cut hM s
  obtain ⟨b⟩ := (divisor hM hs).2
  obtain ⟨e,t⟩ := actual_native_closed_ideal_line_shortExact I M hM
  let S := ShortComplex.mk (nativeIdealLineMultiplication I M)
    (nativePushPullLineUnit I.subschemeι M) e
  have ne : Nontrivial Γ(unitLine X,⊤) := by
    change Nontrivial Γ(X,⊤)
    infer_instance
  let a := (cohomologyBaseLinearEquivOfIso k b 0).trans
    (cohomologyZeroBaseLinearEquiv k X (unitLine X))
  have q := rigid_quotient k S t h (a.symm.injective.nontrivial)
    ((Scheme.Modules.subsingleton_cohomology_congr b 1).mpr (r 0))
  let _ := overClosed k I
  let _ : I.subschemeι.IsOver (Spec (CommRingCat.of k)) := ⟨rfl⟩
  let c := I.subschemeι.cohomologyPushforwardBaseLinearEquiv k (restricted I M) 0
  exact ⟨fun x y => c.symm.injective (q.elim _ _)⟩

end
end EPI.ActualNormalConnecting
