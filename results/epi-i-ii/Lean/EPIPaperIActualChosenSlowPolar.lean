import EPI.SeamCenterMeetClassified

/-! Recover the actual polar coefficient on the *selected* simultaneous
cover. The recorded original solution and its order-two offset suffice;
there is no replacement pencil or newly chosen slow equation. -/
namespace EPI.Incidence.Coble.CenterMeet
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.PlaneBlowup EPI.Incidence.Coble.FastSmooth
open EPI.Incidence.Coble.NodeLocal EPI.Incidence.Coble.LocalDisk EPI.Incidence.Coble.ReesChange
open EPI.Incidence.Coble.Overlap EPI.Incidence.Coble.Normal EPI.Incidence.Coble.FastContacts
open EPI.Incidence.Coble.PlaneOverlap EPI.Incidence.Coble.Torsion
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Bridge
open Image FastCurve EPI.Leading
variable {K : Type*} [Field K]
variable {e : FieldOfDefinition →+* K}
variable {v : Ten → Geometric K × Geometric K}
variable {q s : Bin (Geometric K)} {Y : FastContacts.Family e v q}
variable {V : Cover Y s} {P : Fin 2 → Geometric K}
variable {y : Input → PowerSeries K} {W : Ten → Fin 2 → PowerSeries K}

/-- The actual normalized first-order slow coefficient on the already
chosen cover, including the value rather than merely its nonvanishing. -/
theorem actual_chosen_slow_polar
    (l : Classified V P y W) (hs : s ∈ sections v Cusp.slow)
    (i : Fin 2) (z : Fin 2 → K) (hz : z 0 = 0) :
    eval z (SlowContacts.layers (V.slow.first i) 1) =
      eval (PlaneBlowup.ray i (z 1)) (top 1 (direction V.velocity (affine V.equation))) := by
  let g := generic (genericMap K) y
  have a := l.solution.lifted V.center (generic_inj K)
  have hV : At (standard K) V.velocity g.velocity :=
    fun j => (l.solution.specializes V.center.bound (generic_inj K)).velocity j
  have hm : v 0 = move (step K) g.velocity := by
    rw [l.marks_eq]
    exact Function.update_self ..
  have hMark : MarkedPair (standard K) (site (point e)) v := by
    intro j
    have d := l.toCompatible.toInterchanges.toMarkChanges.marks j
    exact ⟨⟨W j 0, congrFun d.1 0, congrFun d.2 0⟩,
      ⟨W j 1, congrFun d.1 1, congrFun d.2 1⟩⟩
  obtain ⟨r,hr,he⟩ := l.offset
  have hD : g.sextic ∈ markedIdeal (0,0) ^ 2 := by
    rw [← a.first]
    exact (mem_sections.mp a.sextic).2 0
  have h0 := lower_zero hD (by decide : 1 < 2)
  rw [unshift] at h0
  have hC := Coeff.translated (hr.coefficient : Coeff (standard K) (0 : Bin K) r) hMark 0
  rw [map_zero] at hC
  have hL := (SlowContacts.displacement_link a.parameter hV (of_coeff a.special)).add
    (of_coeff hC)
  rw [add_zero] at hL
  have hJ : shift (v 0) g.sextic =
      g.sextic + C (step K) * secant (step K) g.velocity g.sextic := by
    rw [hm,displaced]
  have hTop : top 1 (shift (v 0) s) =
      step K • top 1 (secant (step K) g.velocity g.sextic + shift (v 0) r) := by
    rw [he,map_add,map_mul,shift_C,hJ,
      mul_comm (shift (v 0) r) (C (step K)),add_assoc,← mul_add,
      map_add,h0,zero_add,← MvPolynomial.smul_eq_C_mul,map_smul]
  have hN : step K ≠ 0 := step_ne (generic_inj K)
  have hS : s ∈ markedIdeal (v 0) ^ 1 := (mem_sections.mp hs).2 0
  have ht := (V.slow.first_eq i).value hz
  have hZ : SlowContacts.constantPoint z 0 = 0 := by
    simp [SlowContacts.constantPoint,hz]
  rw [SlowContacts.firstCurve,exceptional_value i hS hZ,hTop,
    MvPolynomial.smul_eq_C_mul,map_mul,eval_C,mul_comm] at ht
  have hW := (of_coeff (Torsion.Coeff.top_pair hL.coefficient 1)).val (SlowContacts.ray_at z i)
  change Related _ _ (eval (PlaneBlowup.ray i (SlowContacts.constantPoint z 1))
    (top 1 (secant (step K) g.velocity g.sextic + shift (v 0) r))) at hW
  rw [mul_right_cancel₀ hN ht] at hW
  exact ((Linked.fixed (standard K) ((V.slow.first i).layer 1)).val
    (SlowContacts.constant_at z)).unique hW

/-- On the literal two marked endpoint rays the coefficient retains the
normalizing scalar from the original aligned velocity. The scalars are
the actual ray scaling, not an arbitrary choice of new line frame. -/
theorem actual_chosen_slow_endpoint_polar
    (l : Classified V P y W) (hs : s ∈ sections v Cusp.slow)
    (i : Fin 2) (z : Fin 2 → K) (b : Bool)
    (hb : Represents (SlowContacts.endVector (point e) b) i z) :
    ∃ c : K, c ≠ 0 ∧ SlowContacts.endVector (point e) b = c • PlaneBlowup.ray i (z 1) ∧
      match b with
      | false => 2 * (point e 0)^5 * (c * eval z (SlowContacts.layers (V.slow.first i) 1)) =
          -(pairs (point e)^2)
      | true => c * eval z (SlowContacts.layers (V.slow.first i) 1) = -1 := by
  obtain ⟨hz,c,hc,he⟩ := hb
  refine ⟨c,hc,he,?_⟩
  have h := actual_chosen_slow_polar l hs i z hz
  have hHom : (top 1 (direction V.velocity (affine V.equation))).IsHomogeneous 1 :=
    homogeneousComponent_isHomogeneous _ _
  cases b
  · have ha := V.aligned.start
    change 2 * (point e 0)^5 *
      eval (SlowContacts.endVector (point e) false)
        (top 1 (direction V.velocity (affine V.equation))) = -(pairs (point e)^2) at ha
    rw [he,hHom.eval_smul,pow_one,← h] at ha
    exact ha
  · have ha := V.aligned.finish
    change eval (SlowContacts.endVector (point e) true)
      (top 1 (direction V.velocity (affine V.equation))) = -1 at ha
    rw [he,hHom.eval_smul,pow_one,← h] at ha
    exact ha

end
end EPI.Incidence.Coble.CenterMeet
