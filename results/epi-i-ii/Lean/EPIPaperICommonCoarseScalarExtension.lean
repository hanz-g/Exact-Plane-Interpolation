import EPIPaperICommonSpecializationRay
import EPIPaperICommonCoarseCoherentHom
import Mathlib.RingTheory.TensorProduct.IsBaseChangePi

/-! I, §7.5. Two base changes from the same module. Reduction of a completed chart is faithful when its kernel is the parameter times the chart. -/

namespace EPI.FastChain.Coarse
noncomputable section
set_option autoImplicit false
universe u
variable {R S T E F G : Type u} [CommRing R] [CommRing S] [CommRing T]
  [AddCommGroup E] [AddCommGroup F] [AddCommGroup G]
  [Module R E] [Module S F] [Module T G]
  {σ : R →+* S} {τ : S →+* T} {f : E → F} {g : F → G}

section
/-! I, §7.5. Scalar extension with an explicit map of rings. -/
/-- Base change with an explicit ring homomorphism. Keeping the underlying
function visible lets the two routes to the completed fibre be compared
even when their induced scalar structures are not definitionally equal. -/
def Extends (σ : R →+* S) (f : E → F) : Prop :=
  let _ := σ.toAlgebra
  let _ := Module.compHom F σ
  let _ : IsScalarTower R S F := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  ∃ l : E →ₗ[R] F, (∀ x, l x = f x) ∧ IsBaseChange S l

theorem Extends.of_map [Algebra R S] [Module R F] [IsScalarTower R S F]
    {l : E →ₗ[R] F} (h : IsBaseChange S l) :
    Extends (algebraMap R S) l := by
  generalize hr : algebraMap R S = r
  have d : ‹Algebra R S› = r.toAlgebra := Algebra.algebra_ext _ _ (fun x => DFunLike.congr_fun hr x)
  cases d.symm
  clear hr
  let _ := r.toAlgebra
  have e : ‹Module R F› = Module.compHom F r := by
    apply Module.ext'
    intro x y
    exact (algebraMap_smul S x y).symm
  cases e.symm
  exact ⟨l,fun _ => rfl,h⟩

theorem Extends.trans (a : Extends σ f) (b : Extends τ g) :
    Extends (τ.comp σ) (g ∘ f) := by
  let _ := σ.toAlgebra
  let _ := τ.toAlgebra
  let _ := (τ.comp σ).toAlgebra
  let _ := Module.compHom F σ
  let _ := Module.compHom G τ
  let _ := Module.compHom G (τ.comp σ)
  have : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower R S G := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : IsScalarTower R S F := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : IsScalarTower S T G := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : IsScalarTower R T G := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  obtain ⟨p,u,h⟩ := a
  obtain ⟨q,v,k⟩ := b
  exact ⟨(q.restrictScalars R).comp p,fun x => (v (p x)).trans (congrArg g (u x)),h.comp k⟩
end

section
/-! I, §7.5. The induced morphism between two scalar extensions, including the principal closed fibre. -/
theorem Extends.between {p : E → G} (a : Extends σ f)
    (b : Extends (τ.comp σ) p) :
    ∃ l : F →ₛₗ[τ] G, Extends τ l ∧ ∀ x, l (f x) = p x := by
  let _ := σ.toAlgebra
  let _ := τ.toAlgebra
  let _ := (τ.comp σ).toAlgebra
  let _ := Module.compHom F σ
  let _ := Module.compHom G τ
  let _ := Module.compHom G (τ.comp σ)
  have : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower R S G := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : IsScalarTower R S F := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : IsScalarTower S T G := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : IsScalarTower R T G := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  obtain ⟨u,x,h⟩ := a
  obtain ⟨v,y,k⟩ := b
  let d := h.lift v
  have H : IsBaseChange T d := by
    apply IsBaseChange.of_comp h
    rw [show d = h.lift v from rfl, h.lift_comp]
    exact k
  let l : F →ₛₗ[τ] G := { toFun := d, map_add' := d.map_add, map_smul' := d.map_smul }
  refine ⟨l,⟨d,fun _ => rfl,H⟩,fun z => ?_⟩
  rw [← x]
  exact (h.lift_eq v z).trans (y z)

theorem Extends.principal {q : R} (a : Extends σ f) (u : Function.Surjective σ)
    (k : ∀ x, σ x = 0 ↔ q ∣ x) :
    Function.Surjective f ∧ ∀ m, f m = 0 ↔ ∃ x, q • x = m := by
  let _ := σ.toAlgebra
  let _ := Module.compHom F σ
  have : IsScalarTower R S F := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  obtain ⟨l,v,h⟩ := a
  rw [← funext v]
  apply Specialization.principal h u
  ext x
  exact (k x).trans Ideal.mem_span_singleton.symm
end

section
/-! I, §7.5. Finite column products and changes of coordinates at both ends. -/
theorem Extends.pi {ι : Type} [Finite ι]
    {M N : ι → Type u} [∀ i, AddCommGroup (M i)] [∀ i, AddCommGroup (N i)]
    [∀ i, Module R (M i)] [∀ i, Module S (N i)] {v : ∀ i, M i → N i}
    (h : ∀ i, Extends σ (v i)) : Extends σ (fun x : ∀ i, M i => fun i => v i (x i)) := by
  let _ := σ.toAlgebra
  let _ : ∀ i, Module R (N i) := fun i => Module.compHom (N i) σ
  have : ∀ i, IsScalarTower R S (N i) :=
    fun _ => IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  unfold Extends at h
  choose l z using h
  refine ⟨LinearMap.pi (fun i => l i ∘ₗ LinearMap.proj i),?_,IsBaseChange.pi l (fun i => (z i).2)⟩
  exact fun x => funext fun i => (z i).1 (x i)

theorem Extends.congr {M N : Type u} [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module S N] (h : Extends σ f) (p : M ≃ₗ[R] E) (e : F ≃ₗ[S] N) :
    Extends σ (fun x => e (f (p x))) := by
  let _ := σ.toAlgebra
  let _ := Module.compHom F σ
  let _ := Module.compHom N σ
  have : IsScalarTower R S F := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : IsScalarTower R S N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  obtain ⟨l,y,v⟩ := h
  refine ⟨(e.restrictScalars R).comp (l.comp p.toLinearMap),fun x => congrArg e (y (p x)),?_⟩
  exact (IsBaseChange.iff_of_equiv_comm (.refl R M) e rfl).mp (IsBaseChange.comp_equiv p l v)
end

section
/-! I, §7.5. Read a completed coordinate after principal specialization. -/
variable {B P : Type u} [CommRing B] [AddCommGroup P] [Module B P] {ρ : T →+* B}

theorem semilinear_descent (t : Function.Surjective τ)
    (l : F →ₛₗ[τ] G) (v : Function.Surjective l)
    (w : F →ₛₗ[ρ.comp τ] P) (k : ∀ x, w x = 0 ↔ l x = 0) :
    ∃ d : G →ₛₗ[ρ] P, Function.Injective d ∧ ∀ x, d (l x) = w x := by
  choose a s using v
  have m (x y : F) : w x = w y ↔ l x = l y := by
    rw [← sub_eq_zero,← map_sub,k,map_sub,sub_eq_zero]
  let d : G →ₛₗ[ρ] P :=
    { toFun := fun x => w (a x)
      map_add' := by
        intro x y
        rw [← map_add,m,s,map_add,s,s]
      map_smul' := by
        intro c x
        obtain ⟨r,rfl⟩ := t c
        change w (a (τ r • x)) = (ρ.comp τ) r • w (a x)
        rw [← map_smulₛₗ,m,s,map_smulₛₗ,s] }
  refine ⟨d,fun x y h => (s x).symm.trans (((m _ _).mp h).trans (s y)),fun x => ?_⟩
  exact (m _ _).mpr (s (l x))

/-- Reduction of a completed coordinate on a column chart. Only a kernel
calculation is needed. In particular no flatness of the closed immersion
is being used. -/
theorem Extends.specialize {q : S} {p : E → G} (a : Extends σ f)
    (b : Extends (τ.comp σ) p) (u : Function.Surjective τ)
    (k : ∀ x, τ x = 0 ↔ q ∣ x)
    (w : F →ₛₗ[ρ.comp τ] P) (y : ∀ x, w x = 0 ↔ ∃ z, q • z = x) :
    ∃ d : G →ₛₗ[ρ] P, Function.Injective d ∧ ∀ x, d (p x) = w (f x) := by
  obtain ⟨l,h,t⟩ := a.between b
  obtain ⟨v,m⟩ := h.principal u k
  obtain ⟨d,i,z⟩ := semilinear_descent u l v w (fun x => (y x).trans (m x).symm)
  exact ⟨d,i,fun x => by rw [← t,z]⟩
end

end
end EPI.FastChain.Coarse
