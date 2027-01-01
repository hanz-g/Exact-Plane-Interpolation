import TauCeti.AlgebraicGeometry.Modules.AffineRestriction
import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree

/-! I 2.6. Morphisms glued from affine refinements and compatible bases. -/

namespace EPI.Incidence.PlaneMotion.BasisMap
noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Opposite
open scoped AlgebraicGeometry Classical
universe u
variable {X : Scheme.{u}} {M N : X.Modules} {ι : Type*} {U : ι → X.Opens}

section
/-! Paper I, Proposition 2.6. Morphisms from a basis of opens. -/
def Covers (U : ι → X.Opens) : Prop :=
  ∀ (V : X.Opens) (x : X), x ∈ V → ∃ i, x ∈ U i ∧ U i ≤ V

theorem nested (M : X.Modules) {V W Z : X.Opens} (s : Γ(M,V))
    (i : W ⟶ V) (k : Z ⟶ W) (g : Z ⟶ V) :
    M.presheaf.map k.op (M.presheaf.map i.op s) = M.presheaf.map g.op s := by
  rw [← ConcreteCategory.comp_apply,← Functor.map_comp,Subsingleton.elim (i.op ≫ k.op) g.op]

theorem detect (c : Covers U) {V : X.Opens} {s t : Γ(N,V)}
    (h : ∀ i (f : U i ⟶ V), N.presheaf.map f.op s = N.presheaf.map f.op t) : s = t := by
  apply TopCat.Presheaf.IsSheaf.section_ext N.isSheaf
  intro x hx
  obtain ⟨i,hi,hv⟩ := c V x hx
  exact ⟨_,hv,hi,h i (homOfLE hv)⟩

variable (c : Covers U)
  (L : ∀ i, Γ(M,U i) →ₗ[Γ(X,U i)] Γ(N,U i))
  (nat : ∀ i j (k : U j ⟶ U i) s, N.presheaf.map k.op (L i s) =
    L j (M.presheaf.map k.op s))

include c nat in
theorem exists_image {V : X.Opens} (s : Γ(M,V)) :
    ∃! t : Γ(N,V), ∀ i (k : U i ⟶ V),
      N.presheaf.map k.op t = L i (M.presheaf.map k.op s) := by
  let W : {i // U i ≤ V} → X.Opens := fun i => U i.1
  let f (i : {i // U i ≤ V}) : W i ⟶ V := homOfLE i.2
  have cover : V ≤ iSup W := by
    intro x hx
    obtain ⟨i,hi,hw⟩ := c V x hx
    exact (le_iSup W ⟨i,hw⟩ : W ⟨i,hw⟩ ≤ iSup W) hi
  let F : TopCat.Sheaf Ab.{u} (X : TopCat.{u}) := ⟨N.presheaf,N.isSheaf⟩
  let p : ∀ i, F.obj.obj (op (W i)) :=
    fun i => L i.1 (M.presheaf.map (f i).op s)
  have h (i : {i // U i ≤ V}) {Z : X.Opens} (g : Z ⟶ W i) (j : ι)
      (k : U j ⟶ Z) :
      N.presheaf.map k.op (N.presheaf.map g.op (p i)) =
        L j (M.presheaf.map (k ≫ g ≫ f i).op s) := by
    rw [nested N _ g k (k ≫ g)]
    exact (nat i.1 j (k ≫ g) _).trans
      (congrArg (L j) (nested M s (f i) _ _))
  have hp : TopCat.Presheaf.IsCompatible F.obj W p := by
    intro i j
    apply detect (N:=N) c
    intro l k
    exact (h i _ l k).trans (h j _ l k).symm
  obtain ⟨t,ht,_⟩ := TopCat.Sheaf.existsUnique_gluing' F W V f cover p hp
  refine ⟨t,fun i k => ht ⟨i,k.le⟩,?_⟩
  intro y hy
  exact detect (N:=N) c (fun i k => (hy i k).trans (ht ⟨i,k.le⟩).symm)
end

section
/-! Paper I, Proposition 2.6. The sheaf morphism assembled from local linear data. -/
variable (c : Covers U)
  (L : ∀ i, Γ(M,U i) →ₗ[Γ(X,U i)] Γ(N,U i))
  (nat : ∀ i j (k : U j ⟶ U i) s, N.presheaf.map k.op (L i s) =
    L j (M.presheaf.map k.op s))

def send {V : X.Opens} (s : Γ(M,V)) : Γ(N,V) :=
  (exists_image c L nat s).exists.choose

theorem send_eq {V : X.Opens} (s : Γ(M,V)) (i : ι) (k : U i ⟶ V) :
    N.presheaf.map k.op (send c L nat s) = L i (M.presheaf.map k.op s) :=
  (exists_image c L nat s).exists.choose_spec i k

def sendLinear (V : X.Opens) : Γ(M,V) →ₗ[Γ(X,V)] Γ(N,V) where
  toFun := send c L nat
  map_add' x y := by
    refine detect c (N:=N) (fun i k => ?_)
    rw [send_eq, map_add (N.presheaf.map k.op).hom, send_eq, send_eq,
      map_add (M.presheaf.map k.op).hom, map_add]
  map_smul' r x := by
    refine detect c (N:=N) (fun i k => ?_)
    rw [RingHom.id_apply,send_eq,M.map_smul,N.map_smul,send_eq,map_smul]

def morphism : M ⟶ N where
  val.app W := ModuleCat.ofHom (X:=M.val.obj W) (Y:=N.val.obj W) (sendLinear c L nat W.unop)
  val.naturality {V W} f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    let z : Γ(M,V.unop) := x
    change send c L nat (M.presheaf.map f.unop.op z) =
      N.presheaf.map f.unop.op (send c L nat z)
    refine detect c (N:=N) (fun i k => ?_)
    rw [send_eq,nested N _ f.unop k (k ≫ f.unop),send_eq,nested M _ f.unop k (k ≫ f.unop)]

theorem morphism_app (i : ι) (s : Γ(M,U i)) :
    (morphism c L nat).app (U i) s = L i s := by
  have h := send_eq c L nat s i (𝟙 _)
  rw [op_id,N.presheaf.map_id,M.presheaf.map_id] at h
  exact h
end

section
/-! Paper I, Proposition 2.6. Restricting the basis to an affine refinement. -/
variable {V W : X.Opens} (hV : IsAffineOpen V) (hW : IsAffineOpen W)
  (h : W ≤ V) [M.IsQuasicoherent] (b : Module.Basis ι Γ(X,V) Γ(M,V))

/-- The coordinate basis on every smaller affine open. -/
def onOpen : Module.Basis ι Γ(X,W) Γ(M,W) := by
  let : Algebra Γ(X,V) Γ(X,W) := (X.presheaf.map (homOfLE h).op).hom.toAlgebra
  let : Module Γ(X,V) Γ(M,W) := Module.compHom _ (algebraMap Γ(X,V) Γ(X,W))
  have : IsScalarTower Γ(X,V) Γ(X,W) Γ(M,W) := IsScalarTower.of_compHom _ _ _
  exact (M.isBaseChange_sectionsRestrictionLinearMap hV hW h (fun _ => rfl)).basis b

theorem onOpen_apply (i : ι) :
    onOpen hV hW h b i = M.presheaf.map (homOfLE h).op (b i) := by
  let : Algebra Γ(X,V) Γ(X,W) := (X.presheaf.map (homOfLE h).op).hom.toAlgebra
  let : Module Γ(X,V) Γ(M,W) := Module.compHom _ (algebraMap Γ(X,V) Γ(X,W))
  have : IsScalarTower Γ(X,V) Γ(X,W) Γ(M,W) := IsScalarTower.of_compHom _ _ _
  exact (M.isBaseChange_sectionsRestrictionLinearMap hV hW h (fun _ => rfl)).basis_apply b i
end

section
/-! Paper I, Proposition 2.6. Naturality and affine refinement. -/
variable {V W : X.Opens} {J : Type*} [Fintype J] (k : W ⟶ V)
  (a : Module.Basis J Γ(X,V) Γ(M,V))
  (p : Γ(M,V) →ₗ[Γ(X,V)] Γ(N,V))
  (q : Γ(M,W) →ₗ[Γ(X,W)] Γ(N,W))

theorem restrict_linear
    (h : ∀ j, N.presheaf.map k.op (p (a j)) = q (M.presheaf.map k.op (a j)))
    (s : Γ(M,V)) :
    N.presheaf.map k.op (p s) = q (M.presheaf.map k.op s) := by
  rw [← a.sum_repr s,map_sum,map_sum (M.presheaf.map k.op).hom,
    map_sum (N.presheaf.map k.op).hom,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,N.map_smul,M.map_smul,map_smul,h]

theorem subcharts {A : ι → X.Opens} (ha : iSup A = ⊤) :
    Covers (X:=X) (fun i : Σ a, {W : X.Opens // IsAffineOpen W ∧ W ≤ A a} => i.2.1) := by
  intro V x hx
  obtain ⟨a,hx'⟩ := TopologicalSpace.Opens.mem_iSup.mp
    (show x ∈ iSup A by rw [ha]; trivial)
  obtain ⟨W,hw,t,k⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
    (show x ∈ A a ⊓ V from ⟨hx',hx⟩)
  exact ⟨⟨a, W,hw,k.trans inf_le_left⟩,t,k.trans inf_le_right⟩
end

end
end EPI.Incidence.PlaneMotion.BasisMap
