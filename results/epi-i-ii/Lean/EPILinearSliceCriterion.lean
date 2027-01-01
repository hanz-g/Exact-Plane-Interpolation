import EPIParameterSpecialization

/-! A diagram criterion for linearity of the actual obstruction on a
fixed curve. A single reduction sequence and its parameter generators
suffice. There is no assumption that the obstructions form a linear
map, that a Kodaira--Spencer isomorphism is known, or that the family
admits a global trivialization. -/
namespace EPI.ExtRow
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualNormalConnecting
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u v w
variable {k : Type u} [Field k] {X Z : Scheme.{u}} [Z.Over (Spec (CommRingCat.of k))]
  {V : Type v} [AddCommGroup V] [Module k V] {ι : Type w}
  {A B : X.Modules} {L : Z.Modules}
  (i : Z ⟶ X) (D : ExtRow A B) (a : unitLine X ⟶ B)
  (q : (pullback i).obj D.E ⟶ L) (s : ι → Γ(X,⊤)) (t : ι → V →ₗ[k] k)

/-- A commuting specialization square for the direction v. -/
def InSlice (v : V) (x : Cohomology L 1) : Prop :=
  ∃ (Y : Scheme.{u}) (f : Y ⟶ X) (g : Z ⟶ Y) (h : g ≫ f = i)
    (M : Y.Modules) (E : ExtRow M M) (b : unitLine Y ⟶ M)
    (φ : D.sc.map (pullback f) ⟶ E.sc) (r : (pullback g).obj M ⟶ L)
    (ε : Γ(Y,⊤)) (c : ι → Γ(Y,⊤)),
    (pullbackObjUnitIso f).inv ≫ (pullback f).map a ≫ φ.τ₃ = b ∧
    alongTower f g r (φ.τ₂ ≫ E.p) = eqToHom (congrArg (fun j => (pullback j).obj D.E) h) ≫ q ∧
    globalSectionsSmul E.E ε = E.p ≫ E.i ∧
    (∀ j, f.appTop (s j) = c j * ε) ∧
    (∀ j, g.appTop (c j) = baseRingToGlobalSections k Z (t j v)) ∧
    onCentre E b g r = x

variable (d : ι → (D.E ⟶ A)) (hd : ∀ j, d j ≫ D.i = globalSectionsSmul D.E (s j))

include hd in
theorem read_slice {v : V} {x : Cohomology L 1} (hx : InSlice i D a q s t v x) :
    ∃ r : (pullback i).obj A ⟶ L, onCentre D a i r = x ∧
      ∀ j, (pullback i).map (d j) ≫ r =
        q ≫ globalSectionsSmul L (baseRingToGlobalSections k Z (t j v)) := by
  obtain ⟨Y,f,g,h,M,E,b,φ,r,ε,c,hb,hq,he,hs,hc,rfl⟩ := hx
  subst i
  rw [eqToHom_refl,Category.id_comp] at hq
  refine ⟨alongTower f g r φ.τ₁,(tower f g D a E b φ hb r).symm,fun j => ?_⟩
  rw [read_parameter f g D E φ r _ (hd j) he (hs j),hq,hc]

include hd in
theorem linear_slices
    (joint : ∀ r r' : (pullback i).obj A ⟶ L,
      (∀ j, (pullback i).map (d j) ≫ r = (pullback i).map (d j) ≫ r') → r = r')
    (F : V → Cohomology L 1) (h : ∀ v, InSlice i D a q s t v (F v)) :
    ∃ l : V →ₗ[k] Cohomology L 1, ∀ v, l v = F v := by
  choose r hr hu using fun v => read_slice i D a q s t d hd (h v)
  obtain ⟨l,hl⟩ := linear_on (fun j => (pullback i).map (d j)) r joint (fun _ => q) t hu 1
    (i.cohomologyPullback A 1 (cohomologyδ D.short 0 1 rfl (element a)))
  exact ⟨l,fun v => (hl v).trans (hr v)⟩

end
end EPI.ExtRow
