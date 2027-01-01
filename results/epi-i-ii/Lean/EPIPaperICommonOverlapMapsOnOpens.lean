import EPIPaperICommonOverlapLineConstruction
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Hom
import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Abelian

/-! I, §7.5. Local morphisms and isomorphisms glue uniquely with formulas on every subopen. -/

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
/-! I, §7.5. Local morphisms that retain their formulas on every smaller open. -/
/-- A local morphism, recorded on all smaller opens so that its
transition formula uses exactly the original section modules. -/
structure MapOn (M N : X.Modules) (U : X.Opens) where
  app : ∀ {W : X.Opens}, W ≤ U → (sectionsFunctor W).obj M →ₗ[Γ(X,W)] (sectionsFunctor W).obj N
  natural : ∀ {V W : X.Opens} (h : W ≤ U) (j : V ⟶ W) (s : Γ(M,W)),
    app (j.le.trans h) (shrink M j s) = shrink N j (app h s)

namespace MapOn

def ofHom (f : M ⟶ N) (U : X.Opens) : MapOn M N U :=
  ⟨fun {W} _ => ((sectionsFunctor W).map f).hom,
    fun _ j s => Hom.naturality_apply f j s⟩

def narrow (f : MapOn M N U) (v : V ≤ U) : MapOn M N V :=
  ⟨fun h => f.app (h.trans v),fun h j s => f.natural (h.trans v) j s⟩

def comp (g : MapOn N P U) (f : MapOn M N U) : MapOn M P U :=
  ⟨fun h => (g.app h).comp (f.app h),fun h j s =>
    (congrArg (g.app (j.le.trans h)) (f.natural h j s)).trans (g.natural h j _)⟩

def toOver (f : MapOn M N U) : M.over U ⟶ N.over U where
  val :=
    { app := fun W => asHom (A:=(sectionsFunctor W.unop.left).obj M)
        (B:=(sectionsFunctor W.unop.left).obj N) (f.app W.unop.hom.le)
      naturality := by
        intro V W k
        ext s
        exact f.natural V.unop.hom.le k.unop.left s }

end MapOn
end

section
/-! I, §7.5. A compatible pair of local maps glues uniquely, with the original formulas on all subopens. -/
theorem MapOn.glue (c : U ⊔ O = ⊤) (f : MapOn M N U) (g : MapOn M N O)
    (e : ∀ (W : X.Opens) (h : W ≤ U) (v : W ≤ O) (s : Γ(M,W)), f.app h s = g.app v s) :
    ∃! φ : M ⟶ N, (∀ (W : X.Opens) (h : W ≤ U) (s : Γ(M,W)), φ.app W s = f.app h s) ∧
      (∀ (W : X.Opens) (v : W ≤ O) (s : Γ(M,W)), φ.app W s = g.app v s) := by
  let D : Bool → X.Opens := fun b => if b then O else U
  have r : ⨆ b, D b = ⊤ := by simpa [D,iSup_bool_eq,sup_comm] using c
  let a : ∀ i, M.over (D i) ⟶ N.over (D i)
    | false => f.toOver
    | true => g.toOver
  have k : ∀ i j (W : X.Opens) (h : W ≤ D i) (v : W ≤ D j) (s : Γ(M,W)),
      (a i).val.app (op (Over.mk (homOfLE h))) s =
        (a j).val.app (op (Over.mk (homOfLE v))) s := by
    rintro (_ | _) (_ | _) W h v s
    · rfl
    · exact e W h v s
    · exact (e W v h s).symm
    · rfl
  refine ⟨SheafOfModules.glueOfOpenCover M N D r a k,
    ⟨SheafOfModules.glueOfOpenCover_app M N D r a k false,
      SheafOfModules.glueOfOpenCover_app M N D r a k true⟩,?_⟩
  intro ψ z
  apply SheafOfModules.glueOfOpenCover_unique
  rintro (_ | _)
  · exact z.1
  exact z.2

theorem ext_two (c : U ⊔ O = ⊤) {f g : M ⟶ N}
    (a : ∀ W ≤ U, ∀ s : Γ(M,W), f.app W s = g.app W s)
    (b : ∀ W ≤ O, ∀ s : Γ(M,W), f.app W s = g.app W s) : f = g :=
  (MapOn.glue c (MapOn.ofHom g U) (MapOn.ofHom g O) (fun _ _ _ _ => rfl)).unique
    ⟨fun W h s => a W h s,fun W h s => b W h s⟩ ⟨fun _ _ _ => rfl,fun _ _ _ => rfl⟩
end

section
/-! I, §7.5. Sectionwise isomorphisms on both opens of the gluing. -/
structure IsoOn (M N : X.Modules) (U : X.Opens) where
  app : ∀ {W : X.Opens}, W ≤ U → (sectionsFunctor W).obj M ≃ₗ[Γ(X,W)] (sectionsFunctor W).obj N
  natural : ∀ {V W : X.Opens} (h : W ≤ U) (j : V ⟶ W) (s : Γ(M,W)),
    app (j.le.trans h) (shrink M j s) = shrink N j (app h s)

namespace IsoOn

def toMap (e : IsoOn M N U) : MapOn M N U :=
  ⟨fun h => (e.app h).toLinearMap,e.natural⟩

def narrow (e : IsoOn M N U) (v : V ≤ U) : IsoOn M N V :=
  ⟨fun h => e.app (h.trans v),fun h j s => e.natural (h.trans v) j s⟩

def symm (e : IsoOn M N U) : IsoOn N M U :=
  ⟨fun h => (e.app h).symm,fun h j s => by
    apply (e.app (j.le.trans h)).injective
    exact (LinearEquiv.apply_symm_apply _ _).trans
      ((e.natural h j ((e.app h).symm s)).trans
        (congrArg (shrink N j) ((e.app h).apply_symm_apply _))).symm⟩

def refl (M : X.Modules) (U : X.Opens) : IsoOn M M U :=
  ⟨fun _ => LinearEquiv.refl _ _,fun _ _ _ => rfl⟩

def trans (e : IsoOn M N U) (f : IsoOn N P U) : IsoOn M P U :=
  ⟨fun h => (e.app h).trans (f.app h),fun h j s =>
    (congrArg (f.app (j.le.trans h)) (e.natural h j s)).trans (f.natural h j _)⟩

def ofMap (f : MapOn M N U) (t : ∀ (W : X.Opens) (h : W ≤ U), Function.Bijective (f.app h)) :
    IsoOn M N U :=
  ⟨fun h => LinearEquiv.ofBijective _ (t _ h), f.natural⟩

end IsoOn
end

section
/-! I, §7.5. Compatible isomorphisms give an actual sheaf isomorphism with the prescribed action. -/
theorem IsoOn.glue (c : U ⊔ O = ⊤) (f : IsoOn M N U) (g : IsoOn M N O)
    (e : ∀ (W : X.Opens) (h : W ≤ U) (v : W ≤ O) (s : Γ(M,W)), f.app h s = g.app v s) :
    ∃ φ : M ≅ N, (∀ (W : X.Opens) (h : W ≤ U) (s : Γ(M,W)), φ.hom.app W s = f.app h s) ∧
      (∀ (W : X.Opens) (v : W ≤ O) (s : Γ(M,W)), φ.hom.app W s = g.app v s) := by
  obtain ⟨φ,⟨a,b⟩,_⟩ := MapOn.glue c f.toMap g.toMap e
  have d : ∀ (W : X.Opens) (h : W ≤ U) (v : W ≤ O) (s : Γ(N,W)),
      (f.app h).symm s = (g.app v).symm s := by
    intro W h v s
    exact (f.app h).symm_apply_eq.mpr ((e W h v _).trans
      ((g.app v).apply_symm_apply s)).symm
  obtain ⟨ψ,⟨x,y⟩,_⟩ := MapOn.glue c f.symm.toMap g.symm.toMap d
  have h₁ : φ ≫ ψ = 𝟙 M := by
    apply ext_two c
    · intro W h s
      exact (x W h _).trans ((congrArg (f.app h).symm (a W h s)).trans
        ((f.app h).symm_apply_apply _))
    intro W h s
    exact (y W h _).trans ((congrArg (g.app h).symm (b W h s)).trans
      ((g.app h).symm_apply_apply _))
  have h₂ : ψ ≫ φ = 𝟙 N := by
    apply ext_two c
    · intro W h s
      exact (a W h _).trans ((congrArg (f.app h) (x W h s)).trans
        ((f.app h).apply_symm_apply _))
    intro W h s
    exact (b W h _).trans ((congrArg (g.app h) (y W h s)).trans
      ((g.app h).apply_symm_apply _))
  exact ⟨⟨φ,ψ,h₁,h₂⟩,a,b⟩
end

end
end EPI.FastChain.Overlap
