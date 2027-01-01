import EPIPaperICommonOverlapLocalSplittings

/-! I, §7.5. Realize any shear on the intersection by a coherent extension with the specified maps and splittings. -/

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
/-! I, §7.5. The shear fixes the inclusion and the quotient, with signs specified. -/
open CategoryTheory.Limits
variable (u : MapOn N M U)

theorem triangular_inl (h : W ≤ U) (z : Γ(M,W)) :
    (triangular u).app h ((biprod.inl : M ⟶ M ⊞ N).app W z) =
      (biprod.inl : M ⟶ M ⊞ N).app W z := by
  let w := (biprod.inl : M ⟶ M ⊞ N).app W z
  have v : (two M N W w).2 = 0 :=
    congrArg (fun f : M ⟶ N => f.app W z) biprod.inl_snd
  apply (two M N W).injective
  refine (triangular_apply u h w).trans (Prod.ext ?_ rfl)
  exact (congrArg ((two M N W w).1 + ·)
    ((congrArg (u.app h) v).trans ((u.app h).map_zero))).trans (add_zero _)

theorem triangular_snd (h : W ≤ U) (z : Γ(M ⊞ N,W)) :
    (biprod.snd : M ⊞ N ⟶ N).app W ((triangular u).app h z) =
      (biprod.snd : M ⊞ N ⟶ N).app W z :=
  congrArg Prod.snd (triangular_apply u h z)
end

section
/-! I, §7.5. The subobject and quotient maps on the glued sheaf. -/
open CategoryTheory.Limits
variable (u : MapOn N M (U ⊓ O)) (c : U ⊔ O = ⊤)

abbrev middle := glued (triangular u)
abbrev atMark := firstOn (triangular u)
abbrev away := secondOn (triangular u)

theorem same_entry (h : W ≤ U) (v : W ≤ O) (x : Γ(M,W)) :
    ((atMark u).app h).symm ((biprod.inl : M ⟶ M ⊞ N).app W x) =
      ((away u).app v).symm ((biprod.inl : M ⟶ M ⊞ N).app W x) := by
  let z := (biprod.inl : M ⟶ M ⊞ N).app W x
  exact ((atMark u).app h).symm_apply_eq.mpr ((transition (triangular u) h v _).trans
    ((congrArg ((triangular u).app (le_inf h v)) (((away u).app v).apply_symm_apply z)).trans
      (triangular_inl u _ x))).symm

theorem same_exit (h : W ≤ U) (v : W ≤ O) (z : Γ(middle u,W)) :
    (biprod.snd : M ⊞ N ⟶ N).app W ((atMark u).app h z) =
      (biprod.snd : M ⊞ N ⟶ N).app W ((away u).app v z) :=
  (congrArg ((biprod.snd : M ⊞ N ⟶ N).app W) (transition (triangular u) h v z)).trans
    (triangular_snd u (le_inf h v) _)

include c in
theorem arrows :
    ∃ (i : M ⟶ middle u) (p : middle u ⟶ N), SplitAt i p (atMark u) ∧ SplitAt i p (away u) := by
  obtain ⟨i,⟨a,b⟩,_⟩ := MapOn.glue c
    ((atMark u).symm.toMap.comp (MapOn.ofHom biprod.inl U))
    ((away u).symm.toMap.comp (MapOn.ofHom biprod.inl O))
    (fun _ => same_entry u)
  obtain ⟨p,⟨d,f⟩,_⟩ := MapOn.glue c
    ((MapOn.ofHom biprod.snd U).comp (atMark u).toMap)
    ((MapOn.ofHom biprod.snd O).comp (away u).toMap)
    (fun _ => same_exit u)
  exact ⟨i,p,⟨fun W h x => (congrArg ((atMark u).app h) (a W h x)).trans
    (((atMark u).app h).apply_symm_apply _),d⟩,⟨fun W v x =>
      (congrArg ((away u).app v) (b W v x)).trans (((away u).app v).apply_symm_apply _),f⟩⟩
end

section
/-! I, §7.5. The extension on the entire curve with both splittings and the prescribed cocycle. -/
open CategoryTheory.Limits
variable {D : EPI.ExtRow M N}

/-- On the two opens we record the actual identifications of the
subobject and quotient as well as the full change of coordinates. -/
structure Realization (D : EPI.ExtRow M N) (u : MapOn N M (U ⊓ O)) where
  near : IsoOn D.E (M ⊞ N) U
  far : IsoOn D.E (M ⊞ N) O
  inside : SplitAt D.i D.p near
  outside : SplitAt D.i D.p far
  change : ∀ (W : X.Opens) (h : W ≤ U) (v : W ≤ O) (z : Γ(D.E,W)),
    near.app h z = (triangular u).app (le_inf h v) (far.app v z)

theorem realize [M.IsFinitePresentation] [N.IsFinitePresentation]
    (u : MapOn N M (U ⊓ O)) (c : U ⊔ O = ⊤) :
    ∃ D : EPI.ExtRow M N, D.E.IsFinitePresentation ∧ Nonempty (Realization D u) := by
  obtain ⟨i,p,a,b⟩ := arrows u c
  exact ⟨⟨middle u,i,p,a.composite b c,a.short b c⟩,glued_finite c _,
    ⟨⟨atMark u,away u,a,b,fun _ => transition (triangular u)⟩⟩⟩

theorem Realization.coords {u : MapOn N M (U ⊓ O)} (R : Realization D u)
    (h : W ≤ U) (v : W ≤ O) (z : Γ(D.E,W)) :
    two M N W (R.near.app h z) =
    ((two M N W (R.far.app v z)).1 + u.app (le_inf h v) (D.p.app W z),D.p.app W z) := by
  refine (congrArg (two M N W) (R.change W h v z)).trans ((triangular_apply u _ _).trans ?_)
  exact congrArg (fun y => ((two M N W (R.far.app v z)).1 + u.app (le_inf h v) y,y))
    (R.outside.out W v z).symm
end

end
end EPI.FastChain.Overlap
