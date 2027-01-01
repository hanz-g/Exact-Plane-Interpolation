import EPIPaperITwoSplitIntersection

/-! An intrinsic ring description at the intersection and off it, using ordinary projective lines. -/
namespace EPI.Incidence.Coble.TwoBranches
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open EPI.Incidence.Coble.Copies
open EPI.Incidence.Marked (FieldOfDefinition)
open Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry
universe u
variable {K : Type u} [Field K] {n : ℕ}
variable {X Y Z U : Scheme.{u}}
variable {I J : X.IdealSheafData} {x : X}

abbrev Line (K : Type u) [Field K] := ProjCoordinates.space K 1

def LinearStalk (K : Type u) [Field K] (R : Type u) [CommRing R] : Prop :=
  ∃ y : Line K, Nonempty (R ≃+* ↑((Line K).presheaf.stalk y))

def OrdinaryStalk (K : Type u) [Field K] (R : Type u) [CommRing R] : Prop :=
  ∃ (y z : Line K) (l : (Line K).presheaf.stalk y →+* K)
      (r : (Line K).presheaf.stalk z →+* K),
    IsClosed {y} ∧ IsClosed {z} ∧ Function.Surjective l ∧ Function.Surjective r ∧
      Nonempty (R ≃+* ↥(patch l r))

structure Decomposition (K : Type u) [Field K] (I J : X.IdealSheafData) : Prop where
  left : Pieces I (Line K)
  right : Pieces J (Line K)
  joint : Pieces (I ⊔ J) (SpecOf K)

abbrev Stalk (I : X.IdealSheafData) (x : X) :=
  X.presheaf.stalk x ⧸ I.stalkIdeal x

theorem Decomposition.cross (s : Decomposition K I J) (h : x ∈ (I ⊔ J).support) :
    IsClosed {x} ∧ OrdinaryStalk K (Stalk (I ⊓ J) x) := by
  obtain ⟨hx,hp⟩ := s.joint.rational h
  rw [support_sup] at h
  obtain ⟨y,hy,u⟩ := s.left.stalk h.1
  obtain ⟨z,hz,v⟩ := s.right.stalk h.2
  obtain ⟨f,sf,kf⟩ := u.channel
  obtain ⟨g,sg,kg⟩ := v.channel
  obtain ⟨p,sp,kp⟩ := hp.channel
  have k : f.ker ⊔ g.ker = p.ker := by rw [kf,kg,kp,stalkIdeal_sup]
  obtain ⟨l,r,sl,sr,_,_,e⟩ := patch_equiv sf sg k sp
  refine ⟨hx,y,z,l,r,hy hx,hz hx,sl,sr,?_⟩
  unfold Stalk
  rwa [stalk_inf,← kf,← kg]

end
end EPI.Incidence.Coble.TwoBranches
