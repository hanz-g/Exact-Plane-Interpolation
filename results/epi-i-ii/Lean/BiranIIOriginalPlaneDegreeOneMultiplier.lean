import EPIPaperICriticalProjectiveX0WeightFrame

/-! The actual degree-one multiplication of twisting sheaves is
constructed directly from their native pointwise section multiplication.
This is the same actual map used in the homogeneous fixed-ideal trace.
No monoidal global tensor identification or chart cover is needed. -/
namespace BiranII.OriginalPlaneDegreeOneMultiplier
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open AlgebraicGeometry.Scheme.Modules
open EPIPaperI.CriticalProjectiveX0WeightFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u v

section Graded
variable {A : Type u} {σ : Type v} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (G : ℕ → σ) [GradedRing G]

def nativeGradedDegreeOneMul (d : ℤ) (l : G 1) :
    Proj.twistingSheaf G d ⟶ Proj.twistingSheaf G (d+1) where
  val.app U := ModuleCat.ofHom (X := (Proj.twistingSheaf G d).val.obj U)
    (Y := (Proj.twistingSheaf G (d+1)).val.obj U)
    ((Proj.twistingSheaf.mul G U.unop d 1).flip
      (Proj.toTwistingSheaf G (rfl : (1 : ℤ) = 1) U.unop l))
  val.naturality {U V} i := by
    apply ConcreteCategory.hom_ext _ _
    intro s
    let s' : Γ(Proj.twistingSheaf G d,U.unop) := s
    let t : Γ(Proj.twistingSheaf G 1,U.unop) :=
      Proj.toTwistingSheaf G (rfl : (1 : ℤ) = 1) U.unop l
    have ht : (Proj.twistingSheaf G 1).presheaf.map i.unop.op t =
        Proj.toTwistingSheaf G (rfl : (1 : ℤ) = 1) V.unop l :=
      Proj.res_toTwistingSheaf (𝒜 := G) (rfl : (1 : ℤ) = 1) i.unop l
    have hm := Proj.twistingSheaf.res_mul (𝒜 := G) (m := d) (n := 1) i.unop s' t
    change Proj.twistingSheaf.mul G V.unop d 1
      ((Proj.twistingSheaf G d).presheaf.map i.unop.op s')
      (Proj.toTwistingSheaf G (rfl : (1 : ℤ) = 1) V.unop l) =
      (Proj.twistingSheaf G (d+1)).presheaf.map i.unop.op
        (Proj.twistingSheaf.mul G U.unop d 1 s' t)
    exact (congrArg (fun v : Γ(Proj.twistingSheaf G 1,V.unop) =>
      Proj.twistingSheaf.mul G V.unop d 1
        ((Proj.twistingSheaf G d).presheaf.map i.unop.op s') v) ht.symm).trans hm.symm

theorem actual_native_graded_degree_one_mul_app (d : ℤ) (l : G 1)
    (U : (Proj G).Opens) (s : Γ(Proj.twistingSheaf G d,U)) :
    (nativeGradedDegreeOneMul G d l).app U s =
      Proj.twistingSheaf.mul G U d 1 s
        (Proj.toTwistingSheaf G (rfl : (1 : ℤ) = 1) U l) := rfl

theorem actual_native_graded_degree_one_mul_homogeneous (d : ℕ) (l : G 1) (f : G d) :
    (nativeGradedDegreeOneMul G (d : ℤ) l).app ⊤
      (Proj.toTwistingSheaf G (rfl : (d : ℤ) = d) ⊤ f) =
      Proj.toTwistingSheaf G (by omega : ((d+1 : ℕ) : ℤ) = (d : ℤ)+1) ⊤
        (⟨(f : A)*(l : A),SetLike.mul_mem_graded f.property l.property⟩ : G (d+1)) := by
  rw [actual_native_graded_degree_one_mul_app]
  exact Proj.mul_toTwistingSheaf (𝒜 := G)
    (rfl : (d : ℤ) = d) (rfl : (1 : ℤ) = 1) ⊤ f l

end Graded

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 2100] Field.toCommRing

def originalPlaneDegreeOneMul (k : Type u) [Field k] (d : ℤ)
    (l : planeGrading k 1) :
    Proj.twistingSheaf (planeGrading k) d ⟶
      Proj.twistingSheaf (planeGrading k) (d+1) :=
  nativeGradedDegreeOneMul (planeGrading k) d l

theorem actual_original_plane_degree_one_mul_app (k : Type u) [Field k]
    (d : ℤ) (l : planeGrading k 1) (U : (Proj (planeGrading k)).Opens)
    (s : Γ(Proj.twistingSheaf (planeGrading k) d,U)) :
    (originalPlaneDegreeOneMul k d l).app U s =
      Proj.twistingSheaf.mul (planeGrading k) U d 1 s
        (Proj.toTwistingSheaf (planeGrading k) (rfl : (1 : ℤ) = 1) U l) :=
  actual_native_graded_degree_one_mul_app (planeGrading k) d l U s

theorem actual_original_plane_degree_one_mul_homogeneous (k : Type u) [Field k]
    (d : ℕ) (l : planeGrading k 1) (f : planeGrading k d) :
    (originalPlaneDegreeOneMul k (d : ℤ) l).app ⊤
      (Proj.toTwistingSheaf (planeGrading k) (rfl : (d : ℤ) = d) ⊤ f) =
      Proj.toTwistingSheaf (planeGrading k) (by omega : ((d+1 : ℕ) : ℤ) = (d : ℤ)+1) ⊤
        (⟨f.val*l.val,SetLike.mul_mem_graded f.property l.property⟩ : planeGrading k (d+1)) :=
  actual_native_graded_degree_one_mul_homogeneous (planeGrading k) d l f

end
end BiranII.OriginalPlaneDegreeOneMultiplier
