import TauCeti.AlgebraicGeometry.Modules.Sections

/-! A unique sectionwise preimage glues on a covering sieve. This
consumes native module arrows and does not assert that a raw
presheaf product is already a sheaf. -/
namespace EPI.SchemeNativePreimageGlue

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry

universe u v

private theorem preimage_of_sieve {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C) {P Q : Cᵒᵖ ⥤ Type u}
    (hP : Presieve.IsSheaf J P) (hQ : Presieve.IsSheaf J Q) (q : P ⟶ Q)
    (hInj : ∀ V : C, Function.Injective (q.app (op V))) {V : C}
    (S : Sieve V) (hS : S ∈ J V) (s : Q.obj (op V))
    (hLoc : ∀ (W : C) (f : W ⟶ V), S f → ∃ t : P.obj (op W), q.app (op W) t = Q.map f.op s) :
    ∃ t : P.obj (op V), q.app (op V) t = s := by
  classical
  let a : Presieve.FamilyOfElements P S.arrows := fun W f hf => (hLoc W f hf).choose
  have hv {W : C} (f : W ⟶ V) (hf : S f) : q.app (op W) (a f hf) = Q.map f.op s :=
    (hLoc W f hf).choose_spec
  have ha : a.Compatible := by
    apply (Presieve.compatible_iff_sieveCompatible a).2
    intro W T f g hf
    apply hInj T
    calc
      _ = Q.map (g ≫ f).op s := hv (g ≫ f) (S.downward_closed hf g)
      _ = Q.map g.op (Q.map f.op s) := by rw [op_comp, Functor.map_comp_apply]
      _ = Q.map g.op (q.app (op W) (a f hf)) :=
        congrArg (Q.map g.op) (hv f hf).symm
      _ = _ := (q.naturality_apply g.op (a f hf)).symm
  let T := hP S hS
  let t := T.amalgamate a ha
  refine ⟨t, (hQ S hS).isSeparatedFor.ext ?_⟩
  intro W f hf
  calc
    Q.map f.op (q.app (op V) t) = q.app (op W) (P.map f.op t) :=
      (q.naturality_apply f.op t).symm
    _ = q.app (op W) (a f hf) := congrArg (q.app (op W)) (T.valid_glue ha f hf)
    _ = Q.map f.op s := hv f hf

/-- Glue a section preimage under the same native morphism, using
componentwise injectivity solely to obtain compatibility. -/
theorem native_exists_app_eq_of_covering_preimages {X : Scheme.{u}} {M N : X.Modules}
    (q : M ⟶ N) (hInj : ∀ V : X.Opens, Function.Injective (q.app V))
    (V : X.Opens) (S : Sieve V) (hS : S ∈ Opens.grothendieckTopology X V)
    (s : Γ(N, V))
    (hLoc : ∀ (W : X.Opens) (f : W ⟶ V), S f →
      ∃ t : Γ(M, W), q.app W t = N.presheaf.map f.op s) :
    ∃ t : Γ(M, V), q.app V t = s := by
  let J := Opens.grothendieckTopology X
  let P := M.presheaf ⋙ forget AddCommGrpCat
  let Q := N.presheaf ⋙ forget AddCommGrpCat
  let g : P ⟶ Q := Functor.whiskerRight q.mapPresheaf (forget AddCommGrpCat)
  have hP : Presieve.IsSheaf J P := (isSheaf_iff_isSheaf_of_type J P).1
    (Presheaf.isSheaf_comp_of_isSheaf J M.presheaf (forget AddCommGrpCat) M.isSheaf)
  have hQ : Presieve.IsSheaf J Q := (isSheaf_iff_isSheaf_of_type J Q).1
    (Presheaf.isSheaf_comp_of_isSheaf J N.presheaf (forget AddCommGrpCat) N.isSheaf)
  exact preimage_of_sieve (C := X.Opens) J hP hQ g hInj S hS s hLoc

end EPI.SchemeNativePreimageGlue
