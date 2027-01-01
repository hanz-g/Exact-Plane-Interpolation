import EPIPaperICommonOverlapPulledPowerCharts
import EPIPaperICommonLineCoverRelativeBound

/-! I, §7.5. One basis over the marked chart gives the frames on both fibres, with the prescribed overlap formula. -/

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
/-! I, §7.5. The basis on the marked chart and its pointwise pullback to any fibre. -/
open CategoryTheory.Limits EPI.FastChain.LineCover
variable {Y : Scheme.{u}} (p : Y ⟶ X)
variable [Fintype ι] [DecidableEq ι] {F : ι → X.Modules}
    (e : IsoOn P (∏ᶜ F) U) (h : W ≤ U) (a : ∀ i, LineFrame (F i) W)

def inColumns : (ι → Γ(X,W)) ≃ₗ[Γ(X,W)] (sectionsFunctor W).obj P :=
  (assemble a).trans (e.app h).symm

def colBasis : Frame P W ι := (Pi.basisFun Γ(X,W) ι).map (inColumns e h a)

omit [DecidableEq ι] in
theorem colBasis_app (i : ι) :
    e.app h (colBasis e h a i) = basis a i := by
  simp only [colBasis,Module.Basis.map_apply,inColumns,LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply,basis]

omit [DecidableEq ι] in
theorem pull_assemble (v : ι → Γ(X,W)) :
    (pullProduct p F).hom.app (p ⁻¹ᵁ W) (p.pullbackSections (∏ᶜ F) W (assemble a v)) =
      assemble (pulledFrames p a) (p.app W ∘ v) := by
  have k := pull_write p a (le_refl W) v
  rw [writeAt_self,writeAt_self] at k
  exact k

omit [DecidableEq ι] in
theorem pull_inColumns (v : ι → Γ(X,W)) :
    p.pullbackSections P W (inColumns e h a v) =
      inColumns (pullMany p e) (p.preimage_mono h) (pulledFrames p a) (p.app W ∘ v) := by
  apply ((pullMany p e).app (p.preimage_mono h)).injective
  refine (pullMany_apply p e h (inColumns e h a v)).trans ?_
  exact (congrArg (fun z => (pullProduct p F).hom.app (p ⁻¹ᵁ W)
    (p.pullbackSections (∏ᶜ F) W z)) ((e.app h).apply_symm_apply _)).trans
      ((pull_assemble p a v).trans
        (((pullMany p e).app (p.preimage_mono h)).apply_symm_apply _).symm)

theorem pull_colBasis (i : ι) :
    sectionMap p P W (colBasis e h a i) =
      colBasis (pullMany p e) (p.preimage_mono h) (pulledFrames p a) i := by
  rw [colBasis,Module.Basis.map_apply,colBasis,Module.Basis.map_apply]
  refine (pull_inColumns p e h a _).trans ?_
  apply congrArg (inColumns _ _ _)
  funext j
  by_cases h : j = i
  · subst j
    simpa only [Pi.basisFun_apply,Function.comp_apply,Pi.single_eq_same] using
      (map_one (p.app W).hom)
  simpa only [Pi.basisFun_apply,Function.comp_apply,Pi.single_eq_of_ne h] using
    (map_zero (p.app W).hom)
end

section
/-! I, §7.5. The same marked basis gives the required frames on the total space and both fibres. -/
open CategoryTheory.Limits EPI.FastChain.LineCover
variable {d : ℕ} {F : Fin (d+1) → X.Modules} {a : ∀ i, LineFrame (F i) U}
    {c : Γ(X,U ⊓ O)} (A : PowerCharts P a c)

def PowerCharts.frame : Frame P U (Fin (d+1)) := colBasis A.near le_rfl a

def PowerCharts.relative {Y Z : Scheme.{u}} (g : Y ⟶ X) (i : Z ⟶ X)
    (u : IsAffineOpen U) (u₁ : IsAffineOpen (g ⁻¹ᵁ U)) (u₀ : IsAffineOpen (i ⁻¹ᵁ U)) :
    RelativeFrame g i P U d where
  aff := u
  gen := u₁
  sp := u₀
  frame := A.frame
  generic := (A.pull g).frame
  closed := (A.pull i).frame
  lift_generic := pull_colBasis g A.near le_rfl a
  lift_closed := pull_colBasis i A.near le_rfl a
end

section
/-! I, §7.5. Restriction and independent scalings in each column of a split presentation. -/
open CategoryTheory.Limits EPI.FastChain.LineCover
variable [Fintype ι] {F : ι → X.Modules}
    (e : IsoOn P (∏ᶜ F) U) (h : W ≤ U) (a : ∀ i, LineFrame (F i) W)

theorem inColumns_read (z : ι → Γ(X,W)) :
    e.app h (inColumns e h a z) = assemble a z :=
  (e.app h).apply_symm_apply _

theorem inColumns_res (i : V ⟶ W) (z : ι → Γ(X,W)) :
    shrink P i (inColumns e h a z) =
      inColumns e (i.le.trans h) (fun j => (a j).restrict i) (res i.le ∘ z) := by
  apply (e.app (i.le.trans h)).injective
  refine (e.natural h i _).trans ((congrArg (shrink (∏ᶜ F) i) (inColumns_read e h a z)).trans ?_)
  exact (congrArg (shrink (∏ᶜ F) i) (writeAt_self a z).symm).trans
    ((writeAt_res a le_rfl i z).trans (inColumns_read e (i.le.trans h)
      (fun j => (a j).restrict i) _).symm)

theorem inColumns_scale (b : ∀ i, LineFrame (F i) W) (r : ι → Γ(X,W))
    (s : ∀ i, (b i).section₀ = r i • (a i).section₀) (z : ι → Γ(X,W)) :
    inColumns e h b z = inColumns e h a (fun i => r i * z i) := by
  apply (e.app h).injective
  refine (inColumns_read e h b z).trans (Eq.trans ?_ (inColumns_read e h a _).symm)
  apply (components F W).injective
  funext i
  have t (c : ∀ j, LineFrame (F j) W) (x : ι → Γ(X,W)) :
      components F W (assemble c x) i = x i • (c i).section₀ :=
    congrFun ((components F W).apply_symm_apply _) i
  refine (t _ _).trans (Eq.trans ?_ (t _ _).symm)
  exact (congrArg (z i • ·) (s i)).trans ((mul_smul _ _ _).symm.trans
    (congrArg (· • (a i).section₀) (mul_comm _ _)))
end

section
/-! I, §7.5. The two reconstructions are related by the same symmetric shear on the overlap. -/
open CategoryTheory.Limits EPI.FastChain.LineCover
variable {d : ℕ} {F : Fin (d+1) → X.Modules} {a : ∀ i, LineFrame (F i) U}
    {c : Γ(X,U ⊓ O)} (A : PowerCharts P a c)

theorem PowerCharts.overlap (h : W ≤ U) (l : W ≤ O) (v : Fin (d+1) → Γ(X,W)) :
    inColumns A.far l (fun j => (a j).restrict (homOfLE h)) v =
      inColumns A.near h (fun j => (a j).restrict (homOfLE h))
        (AffineParameters.shear (res (le_inf h l) c) d v) := by
  apply (A.near.app h).injective
  refine (A.change W h l _).trans ?_
  exact (congrArg ((powerChange a c).app (le_inf h l))
    (inColumns_read A.far l (fun j => (a j).restrict (homOfLE h)) v)).trans
      ((powerChange_apply a c h l v).trans
        (inColumns_read A.near h (fun j => (a j).restrict (homOfLE h)) _).symm)
end

end
end EPI.FastChain.Overlap
