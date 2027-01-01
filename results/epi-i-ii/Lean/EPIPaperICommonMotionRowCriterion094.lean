import EPIPaperICommonMotionAffineGluing094
import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.AlgebraicGeometry.Modules.Sheaf
import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
import TauCeti.AlgebraicGeometry.Modules.Biprod

/-! I 2.6. A local exactness test via one pivot on a finite biproduct. -/

namespace EPI.Incidence.PlaneMotion.BasisMap
noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Opposite
open scoped AlgebraicGeometry Classical
universe u
variable {X : Scheme.{u}} {M N : X.Modules} {ι : Type*} {U : ι → X.Opens}
open AlgebraicGeometry.Scheme.Modules CategoryTheory.Limits

section
/-! Paper I, Proposition 2.6. Exactness on a basis implies sheaf exactness. -/
variable {P : X.Modules} (c : Covers U) (f : M ⟶ N) (g : N ⟶ P)

include c

theorem detect_hom (p q : M ⟶ N)
    (h : ∀ i s, p.app (U i) s = q.app (U i) s) : p = q := by
  apply Scheme.Modules.hom_ext
  intro V
  ext s
  change p.app V s = q.app V s
  apply detect (N:=N) c
  intro i k
  rw [← Hom.naturality_apply,← Hom.naturality_apply,h]

theorem onto (h : ∀ i, Function.Surjective (f.app (U i))) : Epi f := by
  constructor
  intro Z p q hp
  refine detect_hom c p q ?_
  intro i s
  obtain ⟨t,rfl⟩ := h i s
  exact congrArg (fun r : M ⟶ Z => r.app (U i) t) hp

theorem faithful (h : ∀ i, Function.Injective (f.app (U i))) : Mono f := by
  constructor
  intro Z p q hp
  refine detect_hom c p q ?_
  intro i s
  apply h i
  exact congrArg (fun r : Z ⟶ N => r.app (U i) s) hp

theorem exact_basis
    (hf : ∀ i, Function.Injective (f.app (U i)))
    (hg : ∀ i, Function.Surjective (g.app (U i)))
    (e : ∀ i, Function.Exact (f.app (U i)) (g.app (U i))) :
    ∃ h : f ≫ g = 0, (ShortComplex.mk f g h).ShortExact := by
  have z : f ≫ g = 0 := by
    apply detect_hom c
    intro i s
    exact (e i _).mpr ⟨s,rfl⟩
  refine ⟨z, ShortComplex.ShortExact.mk' ((ShortComplex.mk f g z).exact_iff_epi_kernel_lift.mpr ?_) (faithful c f hf) (onto c g hg)⟩
  apply onto c (kernel.lift g f z)
  intro i s
  have h : g.app (U i) ((kernel.ι g).app (U i) s) = 0 :=
    congrArg (fun r : kernel g ⟶ P => r.app (U i) s) (kernel.condition g)
  obtain ⟨t,ht⟩ := (e i _).mp h
  refine ⟨t,?_⟩
  apply (ModuleCat.mono_iff_injective _).mp ((Scheme.Modules.sectionsFunctor (U i)).map_mono (kernel.ι g))
  exact (congrArg (fun r : M ⟶ N => r.app (U i) t) (kernel.lift_ι g f z)).trans ht
end

section
/-! Paper I, Proposition 2.6. Compute maps through a finite sum by sections. -/
variable {P : X.Modules} [Fintype ι] {F : ι → X.Modules} [HasBiproduct F] (V : X.Opens)

def valueAt (s : Γ(M,V)) : (M ⟶ N) →+ Γ(N,V) where
  toFun u := u.app V s
  map_zero' := rfl
  map_add' _ _ := rfl

theorem components (s : Γ(⨁ F,V)) :
    s = ∑ i, (biproduct.ι F i).app V ((biproduct.π F i).app V s) := by
  have t := congrArg (valueAt (M:=⨁ F) (N:=⨁ F) V s)
    (biproduct.total (f:=F))
  rw [map_sum] at t
  exact t.symm

omit [Fintype ι] in
theorem lift_read (f : ∀ i, M ⟶ F i) (i : ι) (s : Γ(M,V)) :
    (biproduct.π F i).app V ((biproduct.lift f).app V s) = (f i).app V s :=
  congrArg (valueAt (M:=M) (N:=F i) V s) (biproduct.lift_π f i)

omit [Fintype ι] in
theorem read_desc (g : ∀ i, F i ⟶ N) (i : ι) (s : Γ(F i,V)) :
    (biproduct.desc g).app V ((biproduct.ι F i).app V s) = (g i).app V s :=
  congrArg (valueAt (M:=F i) (N:=N) V s) (biproduct.ι_desc g i)

theorem through_components (f : ∀ i, M ⟶ F i) (g : ∀ i, F i ⟶ N) (s : Γ(M,V)) :
    (biproduct.desc g).app V ((biproduct.lift f).app V s) =
      ∑ i, (g i).app V ((f i).app V s) := by
  rw [components V ((biproduct.lift f).app V s),map_sum ((biproduct.desc g).app V).hom]
  exact Finset.sum_congr rfl fun i _ => by rw [lift_read,read_desc]

theorem off_pivot (a : ι) (g : ∀ i, F i ⟶ N) (s : Γ(⨁ F,V))
    (hg : Function.Injective ((g a).app V))
    (hz : (biproduct.desc g).app V s = 0)
    (h : ∀ i, i ≠ a → (biproduct.π F i).app V s = 0) : s = 0 := by
  have t : s = (biproduct.ι F a).app V ((biproduct.π F a).app V s) := by
    refine (components V s).trans (Finset.sum_eq_single a ?_ ?_)
    · intro i _ hi
      rw [h i hi,map_zero ((biproduct.ι F i).app V).hom]
    · simp
  rw [t,read_desc] at hz
  have z := hg (hz.trans (map_zero ((g a).app V).hom).symm)
  rw [t,z,map_zero ((biproduct.ι F a).app V).hom]
end

section
/-! Paper I, Proposition 2.6. Local exactness by one invertible pivot. -/
variable {P : X.Modules} [Fintype ι] {F : ι → X.Modules} [HasBiproduct F] (V : X.Opens)
  (f : ∀ i, M ⟶ F i) (g : ∀ i, F i ⟶ N) (a : ι)
  (off : Function.Bijective (fun s => fun j : {i // i ≠ a} => (f j.val).app V s))
  (pivot : Function.Bijective ((g a).app V))
  (zero : ∀ s, ∑ i, (g i).app V ((f i).app V s) = 0)

include off pivot zero in
theorem local_row :
    Function.Injective ((biproduct.lift f).app V) ∧
    Function.Surjective ((biproduct.desc g).app V) ∧
    Function.Exact ((biproduct.lift f).app V) ((biproduct.desc g).app V) := by
  have z (s) : (biproduct.desc g).app V ((biproduct.lift f).app V s) = 0 :=
    (through_components V f g s).trans (zero s)
  refine ⟨?_,?_,?_⟩
  · intro s t e
    apply off.1
    funext j
    exact (lift_read V f j.val s).symm.trans <|
      (congrArg ((biproduct.π F j.val).app V) e).trans (lift_read V f j.val t)
  · intro t
    obtain ⟨s,rfl⟩ := pivot.2 t
    exact ⟨_,read_desc V g a s⟩
  · intro t
    constructor
    · intro ht
      obtain ⟨s,hs⟩ := off.2 (fun j => (biproduct.π F j.val).app V t)
      refine ⟨s,sub_eq_zero.mp <| off_pivot V a g _ pivot.1 ?_ ?_⟩
      · rw [map_sub ((biproduct.desc g).app V).hom,z,ht,sub_zero]
      · intro i hi
        rw [map_sub ((biproduct.π F i).app V).hom,lift_read]
        exact sub_eq_zero.mpr (congrFun hs ⟨i,hi⟩)
    · rintro ⟨s,rfl⟩
      exact z s
end

end
end EPI.Incidence.PlaneMotion.BasisMap
