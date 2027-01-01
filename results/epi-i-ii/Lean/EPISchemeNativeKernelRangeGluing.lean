import ExactPlaneInterpolationCommon.ActualOpenSectionsNativeKernel
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-! Glue the local preimages of a native kernel section through the very
same module morphism. There is no global section-epi assumption. -/

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry

namespace EPI.SchemeNativeKernelRangeGluing

universe u
noncomputable section
variable {Y : Scheme.{u}} {P M Q : Y.Modules} (j : P ⟶ M) (q : M ⟶ Q)

private theorem same_restriction
    {T A B U : Y.Opens} (a : T ⟶ A) (b : T ⟶ B) (f : A ⟶ U) (g : B ⟶ U)
    (s : Γ(M, U)) :
    M.presheaf.map a.op (M.presheaf.map f.op s) =
      M.presheaf.map b.op (M.presheaf.map g.op s) := by
  have h₁ : M.presheaf.map a.op (M.presheaf.map f.op s) = M.presheaf.map (f.op ≫ a.op) s :=
    congrArg (fun l : Γ(M, U) ⟶ Γ(M, T) => l s) (M.presheaf.map_comp f.op a.op).symm
  have h₂ : M.presheaf.map b.op (M.presheaf.map g.op s) = M.presheaf.map (g.op ≫ b.op) s :=
    congrArg (fun l : Γ(M, U) ⟶ Γ(M, T) => l s) (M.presheaf.map_comp g.op b.op).symm
  exact h₁.trans ((congrArg (fun l : op U ⟶ op T => M.presheaf.map l s)
    (Subsingleton.elim (f.op ≫ a.op) (g.op ≫ b.op))).trans h₂.symm)

/-- Local lifts of the same original section agree on the true overlap,
because the very same original inclusion is injective there. -/
theorem overlap_agreement {A B U : Y.Opens} (f : A ⟶ U) (g : B ⟶ U)
    (hInj : Function.Injective (j.app (A ⊓ B))) (s : Γ(M, U)) (a : Γ(P, A)) (b : Γ(P, B))
    (ha : j.app A a = M.presheaf.map f.op s) (hb : j.app B b = M.presheaf.map g.op s) :
    P.presheaf.map (homOfLE (inf_le_left : A ⊓ B ≤ A)).op a =
      P.presheaf.map (homOfLE (inf_le_right : A ⊓ B ≤ B)).op b := by
  let l : A ⊓ B ⟶ A := homOfLE inf_le_left
  let r : A ⊓ B ⟶ B := homOfLE inf_le_right
  apply hInj
  calc
    j.app (A ⊓ B) (P.presheaf.map l.op a) =
        M.presheaf.map l.op (j.app A a) := j.mapPresheaf.naturality_apply l.op a
    _ = M.presheaf.map l.op (M.presheaf.map f.op s) := congrArg (M.presheaf.map l.op) ha
    _ = M.presheaf.map r.op (M.presheaf.map g.op s) := same_restriction l r f g s
    _ = M.presheaf.map r.op (j.app B b) := congrArg (M.presheaf.map r.op) hb.symm
    _ = j.app (A ⊓ B) (P.presheaf.map r.op b) := (j.mapPresheaf.naturality_apply r.op b).symm

/-- Compare the sectionwise range on all opens by testing the exact
actual range locally on an open cover of the scheme. -/
theorem range_eq_kernel_of_open_cover
    {ι : Type*} (V : ι → Y.Opens) (hV : ⨆ i, V i = ⊤)
    (hInj : ∀ T : Y.Opens, Function.Injective (j.app T))
    (hLocal : ∀ (T : Y.Opens) (i : ι), T ≤ V i →
      LinearMap.range (j.appₗ T) = (q.appₗ T).ker) (U : Y.Opens) :
    LinearMap.range (j.appₗ U) = (q.appₗ U).ker := by
  classical
  let A : ι → Y.Opens := fun i => U ⊓ V i
  let k (i : ι) : A i ⟶ U := homOfLE inf_le_left
  have hCover : U ≤ ⨆ i, A i := by
    intro x hx
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hV.ge (Set.mem_univ x))
    exact Opens.mem_iSup.mpr ⟨i, Opens.mem_inf.mpr ⟨hx, hi⟩⟩
  have hR (i : ι) : LinearMap.range (j.appₗ (A i)) = (q.appₗ (A i)).ker :=
    hLocal (A i) i inf_le_right
  let FP : TopCat.Sheaf AddCommGrpCat Y := ⟨P.presheaf, P.isSheaf⟩
  let FM : TopCat.Sheaf AddCommGrpCat Y := ⟨M.presheaf, M.isSheaf⟩
  let FQ : TopCat.Sheaf AddCommGrpCat Y := ⟨Q.presheaf, Q.isSheaf⟩
  ext z
  constructor
  · intro hz
    obtain ⟨s, rfl⟩ := LinearMap.mem_range.mp hz
    have hKill : q.app U (j.app U s) = 0 := by
      apply FQ.eq_of_locally_eq' A U k hCover
      intro i
      let t := P.presheaf.map (k i).op s
      have hj : (j.appₗ (A i)) t ∈ (q.appₗ (A i)).ker :=
        (hR i) ▸ (LinearMap.mem_range.mpr ⟨t, rfl⟩ :
          (j.appₗ (A i)) t ∈ LinearMap.range (j.appₗ (A i)))
      have hq : q.app (A i) (j.app (A i) t) = 0 :=
        (Scheme.Modules.Hom.appₗ_apply q (A i) (j.app (A i) t)).symm.trans
          (LinearMap.mem_ker.mp hj)
      change Q.presheaf.map (k i).op (q.app U (j.app U s)) = Q.presheaf.map (k i).op 0
      calc
        Q.presheaf.map (k i).op (q.app U (j.app U s)) =
            q.app (A i) (M.presheaf.map (k i).op (j.app U s)) :=
          (q.mapPresheaf.naturality_apply (k i).op (j.app U s)).symm
        _ = q.app (A i) (j.app (A i) t) :=
          congrArg (q.app (A i)) (j.mapPresheaf.naturality_apply (k i).op s).symm
        _ = _ := hq.trans (map_zero (Q.presheaf.map (k i).op).hom).symm
    exact LinearMap.mem_ker.mpr ((Scheme.Modules.Hom.appₗ_apply q U (j.app U s)).trans hKill)
  · intro hz
    have hKill : q.app U z = 0 :=
      (Scheme.Modules.Hom.appₗ_apply q U z).symm.trans (LinearMap.mem_ker.mp hz)
    have hLocalLift (i : ι) : ∃ s : Γ(P, A i),
        j.app (A i) s = M.presheaf.map (k i).op z := by
      let zi := M.presheaf.map (k i).op z
      have hi : q.app (A i) zi = 0 :=
        (q.mapPresheaf.naturality_apply (k i).op z).trans
          ((congrArg (Q.presheaf.map (k i).op) hKill).trans (map_zero _))
      have hk : zi ∈ (q.appₗ (A i)).ker :=
        LinearMap.mem_ker.mpr ((Scheme.Modules.Hom.appₗ_apply q (A i) zi).trans hi)
      obtain ⟨s, hs⟩ := LinearMap.mem_range.mp ((hR i).symm ▸ hk)
      exact ⟨s, (Scheme.Modules.Hom.appₗ_apply j (A i) s).symm.trans hs⟩
    choose s hs using hLocalLift
    have hCompatible : TopCat.Presheaf.IsCompatible FP.obj A s := by
      intro i i'
      exact overlap_agreement j (k i) (k i') (hInj (A i ⊓ A i')) z (s i) (s i') (hs i) (hs i')
    obtain ⟨t, ht, _⟩ := FP.existsUnique_gluing' A U k hCover s hCompatible
    have hImg : j.app U t = z := by
      apply FM.eq_of_locally_eq' A U k hCover
      intro i
      exact (j.mapPresheaf.naturality_apply (k i).op t).symm.trans
        ((congrArg (j.app (A i)) (ht i)).trans (hs i))
    exact LinearMap.mem_range.mpr ⟨t, (Scheme.Modules.Hom.appₗ_apply j U t).trans hImg⟩

end
end EPI.SchemeNativeKernelRangeGluing
