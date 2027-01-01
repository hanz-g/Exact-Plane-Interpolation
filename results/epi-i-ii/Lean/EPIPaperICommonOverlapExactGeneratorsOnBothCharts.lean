import EPIPaperICommonOverlapGluingCoordinates

/-! I, §7.5. Lift all three generators and keep exactly the same coordinates on both charts. -/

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
/-! I, §7.5. Lift the prescribed ordinary generators together on a neighbourhood, retaining each symmetric column exactly. -/
variable {Y : Scheme.{u}} {p : Y ⟶ X} [IsClosedImmersion p]
    {T : Y.Opens} {y : Y}

theorem OnFibre.lift_above (a : OnFibre p M T) (t : y ∈ T) :
    ∃ U : X.Opens, p y ∈ U ∧
      ∀ V ≤ U, ∀ w : p ⁻¹ᵁ V ≤ T, ∃ m : LineFrame M V,
        (m.over p le_rfl).section₀ = gen a.gen₀ w := by
  obtain ⟨U,_,f,k,m,r⟩ := a.ord.lift p a.gen₀ le_rfl t
  exact ⟨U,f,fun _ l _ => ⟨_,pull_gen a.gen₀ l k r⟩⟩

theorem OnFibre.three (a : OnFibre p M T) (b : OnFibre p N T) (c : OnFibre p P T)
    (t : y ∈ T) :
    ∃ U : X.Opens, p y ∈ U ∧
      ∀ V ≤ U, ∀ w : p ⁻¹ᵁ V ≤ T, ∃ (m : LineFrame M V) (n : LineFrame N V) (r : LineFrame P V),
        ∀ (d : ℕ) (j : Fin (d+1)),
          (columnFrame m n r d j).onPreimage p =
            (a.col b c d j).gen₀.restrict (homOfLE w) := by
  obtain ⟨A,x,h⟩ := a.lift_above t
  obtain ⟨B,z,i⟩ := b.lift_above t
  obtain ⟨C,y',k⟩ := c.lift_above t
  refine ⟨A ⊓ B ⊓ C,⟨⟨x,z⟩,y'⟩,?_⟩
  intro V v w
  obtain ⟨m,f⟩ := h V (v.trans (inf_le_left.trans inf_le_left)) w
  obtain ⟨n,g⟩ := i V (v.trans (inf_le_left.trans inf_le_right)) w
  obtain ⟨r,q⟩ := k V (v.trans inf_le_right) w
  refine ⟨m,n,r,fun d j => line_eq ?_⟩
  exact (gen_self _).symm.trans (a.col_eq b c w le_rfl f g q d j)
end

section
/-! I, §7.5. The chosen line generators read vector coordinates on every smaller open. -/
open CategoryTheory.Limits
variable {T A : X.Opens} [Fintype ι] {F : ι → X.Modules}
    (a : IsoOn P (∏ᶜ F) U) (b : ∀ i, LineFrame (F i) T)

def splitRow (u : W ≤ U) (t : W ≤ T) :
    (sectionsFunctor W).obj P ≃ₗ[Γ(X,W)] (ι → Γ(X,W)) :=
  (a.app u).trans (writeAt b t).symm

theorem split_written (u : W ≤ U) (t : W ≤ T) (z : ι → Γ(X,W)) :
    (splitRow a b u t).symm z =
      inColumns a u (fun i => (b i).restrict (homOfLE t)) z := rfl

theorem split_res (u : W ≤ U) (t : W ≤ T) (g : V ⟶ W) (s : Γ(P,W)) :
    splitRow a b (g.le.trans u) (g.le.trans t) (shrink P g s) =
      baseMap g ∘ splitRow a b u t s := by
  apply (writeAt b (g.le.trans t)).injective
  simp only [splitRow,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
  exact (a.natural u g s).trans (((congrArg (shrink _ g)
    ((writeAt b t).apply_symm_apply (a.app u s))).symm).trans (writeAt_res _ _ _ _))

def splitRows (u : A ≤ U) (t : A ≤ T) : LocalRows P A ι where
  row w := splitRow a b (w.trans u) (w.trans t)
  natural w i z := split_res a b (w.trans u) (w.trans t) i z
end

section
/-! I, §7.5. For the lifted generators there are no additional scalar changes on the overlap. -/
open CategoryTheory.Limits
variable {T : X.Opens} {d : ℕ} {F : Fin (d+1) → X.Modules}
    {a : ∀ i, LineFrame (F i) U} {c : Γ(X,U ⊓ O)} (A : PowerCharts P a c)
    (b : ∀ i, LineFrame (F i) T)

theorem PowerCharts.row_change (u : W ≤ U) (l : W ≤ O) (z : Γ(P,W)) :
    splitRow A.near a u u z =
      AffineParameters.shear (res (le_inf u l) c) d (splitRow A.far a l u z) := by
  apply (splitRow A.near a u u).symm.injective
  erw [LinearEquiv.symm_apply_apply,split_written,← A.overlap u l]
  exact ((splitRow A.far a l u).symm_apply_apply _).symm

theorem PowerCharts.matching (t : U ≤ T)
    (e : ∀ i, a i = (b i).restrict (homOfLE t))
    (u : W ≤ U) (l : W ≤ O) (z : Γ(P,W)) :
    splitRow A.near a u u z =
      AffineParameters.shear (res (le_inf u l) c) d (splitRow A.far b l (u.trans t) z) := by
  rw [A.row_change u l z]
  have h : (fun i => (a i).restrict (homOfLE u)) =
      (fun i => (b i).restrict (homOfLE (u.trans t))) := by
    funext i
    rw [e]
    exact line_eq (gen_shrink (b i) t (homOfLE u))
  unfold splitRow writeAt
  rw [h]
end

end
end EPI.FastChain.Overlap
