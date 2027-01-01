import EPIPaperICommonFibreConductorFrames

/-! I, §7.5. Glue factorizations on an open basis by uniqueness. The resulting map exhibits the conductor kernel. -/

namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti EPI.NativeSymmetricLineSheaf
open TauCeti.SymmetricAlgebra (homogeneousSubmoduleMapₛₗ)
open scoped TensorProduct AlgebraicGeometry
universe u
variable {X Y : Scheme.{u}} {U : X.Opens} {V T : X.Modules}
    {m : ℕ} (g : Y ⟶ X)


section
/-! Check monomorphisms of sheaves of modules by injectivity on sections over a basis. -/
namespace BasisLift
open TopologicalSpace
variable {Q : X.Modules} {ι : Type*} {B : ι → X.Opens}
    (a : T ⟶ Q) (f : V ⟶ Q)

def InjectiveOn (f : V ⟶ Q) (U : X.Opens) : Prop :=
  Function.Injective (fun v : Γ(V,U) => f.app U v)

theorem mono (h : Opens.IsBasis (Set.range B)) (p : ∀ i, InjectiveOn f (B i)) :
    Mono f := by
  constructor
  intro P u v e
  refine TauCeti.SheafOfModules.hom_ext_of_isBasis (M:=P) (N:=V) h ?_
  intro i x
  exact p i (ConcreteCategory.congr_hom (congrArg (fun k => Hom.app k (B i)) e) x)

def Hits (a : T ⟶ Q) (f : V ⟶ Q) (U : X.Opens) : Prop :=
  ∀ x : Γ(T,U), ∃ y : Γ(V,U), f.app U y = a.app U x

theorem linearLift (p : InjectiveOn f U) (q : Hits a f U) :
    ∃ l : Γ(T,U) →ₗ[Γ(X,U)] Γ(V,U), ∀ x, f.app U (l x) = a.app U x := by
  unfold Hits at q
  choose l hl using q
  refine ⟨{ toFun := l, map_add' := ?_, map_smul' := ?_ },hl⟩
  · intro x y
    apply p
    change f.app U (l (x + y)) = f.app U (l x + l y)
    rw [hl]
    exact (map_add (a.app U).hom x y).trans
      ((congrArg₂ (· + ·) (hl x).symm (hl y).symm).trans
        (map_add (f.app U).hom (l x) (l y)).symm)
  · intro r x
    apply p
    change f.app U (l (r • x)) = f.app U (r • l x)
    rw [hl,Hom.app_smul,Hom.app_smul,hl]

end BasisLift
end

section
/-! Local preimages glue by injectivity, even for sheaves whose source need not be locally free. -/
namespace BasisLift
open TopologicalSpace
variable {Q : X.Modules} {ι : Type*} {B : ι → X.Opens}
    (a : T ⟶ Q) (f : V ⟶ Q)

theorem factor (h : Opens.IsBasis (Set.range B))
    (p : ∀ i, InjectiveOn f (B i)) (q : ∀ i, Hits a f (B i)) :
    ∃! l : T ⟶ V, l ≫ f = a := by
  choose φ he using fun i => linearLift a f (p i) (q i)
  have hφ {i j : ι} (k : B i ⟶ B j) (x : Γ(T,B j)) :
      φ i (T.presheaf.map k.op x) = V.presheaf.map k.op (φ j x) := by
    apply p i
    change f.app (B i) _ = f.app (B i) _
    rw [he,Hom.naturality_apply,Hom.naturality_apply,he]
  have : Mono f := mono f h p
  let l : T ⟶ V := TauCeti.SheafOfModules.homOfIsBasis (M:=T) (N:=V) h φ hφ
  have hl : l ≫ f = a := by
    refine TauCeti.SheafOfModules.hom_ext_of_isBasis (M:=T) (N:=Q) h ?_
    intro i x
    have u : l.app (B i) x = φ i x :=
      TauCeti.SheafOfModules.homOfIsBasis_app (M:=T) (N:=V) h φ hφ i x
    exact (congrArg (f.app (B i)) u).trans (he i x)
  exact ⟨l,hl,fun _ hv => (cancel_mono f).mp (hv.trans hl.symm)⟩

end BasisLift
end

section
/-! The local lifting criterion on a basis represents every map into the kernel by a unique map to the original sheaf. -/
open TopologicalSpace
open CategoryTheory.Limits hiding pullback

variable {Z : Scheme.{u}} {ι : Type*} {g} {B : ι → X.Opens}

namespace NodePair
variable (s t : NodePair g Z)

theorem node_equality (a : T ⟶ back g V) (e : a ≫ s.delta V = 0) :
    a ≫ s.l.evaluate V = a ≫ s.r.evaluate V := by
  rwa [delta,Preadditive.comp_sub,sub_eq_zero] at e

theorem basis_factor (h : Opens.IsBasis (Set.range B)) (q : ∀ i, s.LocalLift t V (B i))
    (a : T ⟶ back g V) (e : a ≫ s.differences t V = 0) :
    ∃! l : T ⟶ V, l ≫ inclusion g V = a := by
  have f := s.node_equality a (by
    simpa only [differences,Category.assoc,prod.lift_fst,Limits.zero_comp] using
      congrArg (· ≫ prod.fst) e)
  have k := t.node_equality a (by
    simpa only [differences,Category.assoc,prod.lift_snd,Limits.zero_comp] using
      congrArg (· ≫ prod.snd) e)
  apply BasisLift.factor a (inclusion g V) h (fun i => (q i).injective)
  intro i u
  exact ((q i) (a.app (B i) u)
    (ConcreteCategory.congr_hom (congrArg (fun r => Hom.app r (B i)) f) u)
    (ConcreteCategory.congr_hom (congrArg (fun r => Hom.app r (B i)) k) u)).exists

end NodePair
end

section
/-! Unique lifting on a basis suffices for exactness at the middle of the conductor complex. -/
open TopologicalSpace
open CategoryTheory.Limits hiding pullback

variable {Z : Scheme.{u}} {ι : Type*} {g} {B : ι → X.Opens}

namespace NodePair
variable (s t : NodePair g Z)

theorem exact_of_basis (h : Opens.IsBasis (Set.range B)) (q : ∀ i, s.LocalLift t V (B i)) :
    Mono (inclusion g V) ∧ (s.conductor t V).Exact := by
  have m : Mono (inclusion g V) := BasisLift.mono _ h (fun i => (q i).injective)
  let S := s.conductor t V
  have : Mono S.f := m
  refine ⟨m, S.exact_of_f_is_kernel (KernelFork.IsLimit.ofι' S.f S.zero ?_)⟩
  intro A a e
  have H := (s.basis_factor t h q a e).exists
  exact ⟨H.choose,H.choose_spec⟩

end NodePair
end

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
