import EPIPaperICommonOverlapExactGeneratorsOnBothCharts
import EPIPaperICommonCoarseTheAdaptedBasis

/-! I, §7.5. Correct the two local trivializations, glue the ordinary basis and compute its exact restriction at the marked point. -/

namespace EPI.FastChain.Overlap
noncomputable section
set_option autoImplicit false
open CategoryTheory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Coble.TwoWeights.BinaryFrame
open scoped AlgebraicGeometry
universe u
variable {X : Scheme.{u}} {M N : X.Modules} {U O W V : X.Opens} {ι : Type}
variable {P : X.Modules}

section
/-! I, §7.5. Apply one change of ordinary generators on every smaller open. -/
open Coarse
variable {d : ℕ} (r : LocalRows P U (Fin (d+1))) {p q : Two Γ(X,U)}
    (l : Function.LeftInverse q p) (h : Function.LeftInverse p q)

include l h in
def LocalRows.moved : LocalRows P U (Fin (d+1)) where
  row t := (r.row t).trans (actEquiv (extendPair_left (res t) l) (extendPair_left (res t) h) d)
  natural t i s := by
    have e : (baseMap i).comp (res t) = res (i.le.trans t) :=
      RingHom.ext (trans t i.le)
    change Coarse.act (extendPair (res (i.le.trans t)) p) d (r.row (i.le.trans t) (shrink P i s)) =
      baseMap i ∘ Coarse.act (extendPair (res t) p) d (r.row t s)
    erw [r.natural t i s,← e,extend_trans,act_over]

theorem LocalRows.moved_row (t : W ≤ U) (s : Γ(P,W)) :
    (r.moved l h).row t s = Coarse.act (extendPair (res t) p) d (r.row t s) := rfl

theorem LocalRows.moved_top (s : Γ(P,U)) :
    (r.moved l h).row le_rfl s = Coarse.act p d (r.row le_rfl s) := by
  have e : res (le_refl U) = RingHom.id Γ(X,U) := RingHom.ext res_self
  erw [r.moved_row,e,extend_id]
end

section
/-! I, §7.5. Match the ordinary and pivot coordinates after the shear on every subopen of the affine overlap. -/
open CategoryTheory.Limits
variable {T : X.Opens} {d : ℕ} {F : Fin (d+1) → X.Modules}
    {a : ∀ i, LineFrame (F i) U} {c : Γ(X,U ⊓ O)} (A : PowerCharts P a c)
    (b : ∀ i, LineFrame (F i) T)
open Coarse LineCover
variable {x x' : Two Γ(X,U)} {y y' : Two Γ(X,T ⊓ O)}

theorem PowerCharts.common_frame (t : U ≤ T) (c₀ : T ≤ U ⊔ O)
    (e : ∀ i, a i = (b i).restrict (homOfLE t))
    (p : Function.LeftInverse x' x) (p' : Function.LeftInverse x x')
    (q : Function.LeftInverse y' y) (q' : Function.LeftInverse y y')
    (h : ∀ {W : X.Opens} (i : W ≤ U) (j : W ≤ O) (z : Fin (d+1) → Γ(X,W)),
      Coarse.act (extendPair (res i) x) d (AffineParameters.shear (res (le_inf i j) c) d z) =
      Coarse.act (extendPair (res (le_inf (i.trans t) j)) y) d z) :
    ∃ G : Frame P T (Fin (d+1)),
      (∀ i, Coarse.act x d (splitRow A.near a le_rfl le_rfl (shrink P (homOfLE t) (G i))) =
        Pi.single i 1) ∧
      (∀ i, Coarse.act y d (splitRow A.far b inf_le_right inf_le_left
        (shrink P (homOfLE inf_le_left) (G i))) = Pi.single i 1) := by
  let n := splitRows A.near a (le_refl U) le_rfl
  let f := splitRows A.far b (inf_le_right : T ⊓ O ≤ O) inf_le_left
  have v : T ≤ U ⊔ T ⊓ O := by
    rw [sup_inf_left,sup_eq_right.mpr t]
    exact le_inf le_rfl c₀
  have w {W : X.Opens} (i : W ≤ U) (j : W ≤ T ⊓ O) (s : Γ(P,W)) :
      (n.moved p p').row i s = (f.moved q q').row j s := by
    have k : n.row i s = AffineParameters.shear (res (le_inf i (j.trans inf_le_right)) c) d
        (f.row j s) := A.matching b t e i _ s
    exact (congrArg (Coarse.act (extendPair (res i) x) d) k).trans
      (h i (j.trans inf_le_right) (f.row j s))
  obtain ⟨G,g,l⟩ := (n.moved p p').glue (f.moved q q') t inf_le_left v w
  exact ⟨G,fun i => (n.moved_top p p' (shrink P (homOfLE t) (G i))).symm.trans (g i),
    fun i => (f.moved_top q q' (shrink P (homOfLE inf_le_left) (G i))).symm.trans (l i)⟩
end

section
/-! I, §7.5. The frame found by row comparison at the marked point is exactly the adapted symmetric basis. -/
open CategoryTheory.Limits
variable {T : X.Opens} {d : ℕ} {F : Fin (d+1) → X.Modules}
    {a : ∀ i, LineFrame (F i) U} {c : Γ(X,U ⊓ O)} (A : PowerCharts P a c)
    (b : ∀ i, LineFrame (F i) T)
open Coarse LineCover
open FirstRank (reframe)

theorem PowerCharts.frame_coordinates (s : Γ(P,U)) :
    A.frame.equivFun s = splitRow A.near a le_rfl le_rfl s := by
  have g : (fun i => (a i).restrict (homOfLE (le_refl U))) = a :=
    funext fun i => line_eq (gen_self (a i))
  unfold frame colBasis splitRow writeAt
  rw [g,Module.Basis.map_equivFun,Pi.basisFun_equivFun]
  rfl

theorem PowerCharts.marked_value (a₀ : Γ(X,U)ˣ) (b₀ : Γ(X,U))
    (s : Γ(P,U)) (j : Fin (d+1))
    (q : Coarse.act (pivot a₀ 0 b₀) d (splitRow A.near a le_rfl le_rfl s) = Pi.single j 1) :
    s = reframe (V:=ModuleCat.of Γ(X,U) (Bool → Γ(X,U))) A.frame (std Γ(X,U)) (adaptedPair a₀ b₀) j := by
  apply (reframe (V:=ModuleCat.of Γ(X,U) (Bool → Γ(X,U))) A.frame (std Γ(X,U)) (adaptedPair a₀ b₀)).equivFun.injective
  funext i
  erw [Module.Basis.equivFun_self]
  unfold reframe
  erw [Module.Basis.equivFun_ofEquivFun]
  change (write (std Γ(X,U)) d).symm
    (write (adaptedPair a₀ b₀) d (A.frame.equivFun s)) i = _
  erw [A.frame_coordinates s,← adapted_write,LinearEquiv.symm_apply_apply,q]
  simp [Pi.single_apply,eq_comm]
end

end
end EPI.FastChain.Overlap
