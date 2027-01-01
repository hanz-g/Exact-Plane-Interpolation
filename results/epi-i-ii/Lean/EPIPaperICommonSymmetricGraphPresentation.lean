import EPIPaperICommonSymmetricTriangularGraph

/-! Triangular coordinates for the actual pullback of a pole extension in a fixed split bundle -/

namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
open TauCeti.SymmetricAlgebra (homogeneousSubmodule)
universe u v

open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti EPI.NativeSymmetricLineSheaf EPI.NativeSymmetricLineQuotient
open EPI.NativeSymmetricLineGlobalFilteredDivision
open scoped TensorProduct AlgebraicGeometry
variable {X : Scheme.{u}} {V W T : X.Modules}
variable {U O : X.Opens} {m : ℕ}

open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open TopologicalSpace
open CategoryTheory.Limits
open AffineParameters
variable {A : X.Modules} (D : EPI.ExtRow A T) (b : V ⟶ T)
open Lift (first)

section
/-! The fixed ambient bundle and its basis on a doubly trivializing chart -/
namespace Presented

def ambient (W V : X.Modules) : EPI.ExtRow W V where
  E := W ⊞ V
  i := biprod.inl
  p := biprod.snd
  w := biprod.inl_snd
  short := by
    let S := ShortComplex.mk (biprod.inl : W ⟶ W ⊞ V) biprod.snd biprod.inl_snd
    let s : S.Splitting :=
      ⟨biprod.fst,biprod.inr,biprod.inl_fst,biprod.inr_snd,biprod.total⟩
    exact s.shortExact

theorem pair [W.IsQuasicoherent] [V.IsQuasicoherent] (h : IsAffineOpen U)
    (w : LineFrame W U) (v : LineFrame V U) :
    ∃ c : Pair (W ⊞ V) U,
      c false = (biprod.inl : W ⟶ W ⊞ V).app U w.section₀ ∧
      c true = (biprod.inr : V ⟶ W ⊞ V).app U v.section₀ := by
  let y := (biprod.inr : V ⟶ W ⊞ V).app U v.section₀
  have p : (ambient W V).p.app U y = v.section₀ := by
    change (biprod.inr ≫ (biprod.snd : W ⊞ V ⟶ V)).app U _ = _
    rw [biprod.inr_snd]
    rfl
  obtain ⟨c,a,d⟩ := adapted (ambient W V).short h w v y p
  exact ⟨c,a.includes.symm,d⟩

def embed : (D.along b).E ⟶ (D.E ⊞ V) :=
  let f : (D.along b).E ⟶ D.E ⊞ V := first D b ≫ biprod.inl
  let g : (D.along b).E ⟶ D.E ⊞ V := (D.along b).p ≫ biprod.inr
  f + g

theorem embed_app (y : Γ((D.along b).E,U)) :
    (embed D b).app U y = (biprod.inl : D.E ⟶ D.E ⊞ V).app U ((first D b).app U y) +
    (biprod.inr : V ⟶ D.E ⊞ V).app U ((D.along b).p.app U y) := rfl
end Presented
end

section
/-! Affine equations for the diagonal and the graphing coefficient -/
namespace Presented

theorem diagonal (e : LineFrame A U) (w : LineFrame D.E U) :
    ∃ r : Γ(X,U), D.i.app U e.section₀ = r • w.section₀ ∧
      Function.Injective (fun x : Γ(X,U) => r*x) := by
  obtain ⟨r,k⟩ := w.at_self.2 (D.i.app U e.section₀)
  refine ⟨r,k.symm,?_⟩
  intro x y h
  apply e.at_self.1
  have j := (ModuleCat.mono_iff_injective ((sectionsFunctor U).map D.i)).mp inferInstance
  apply j
  change D.i.app U (x • e.section₀) = D.i.app U (y • e.section₀)
  dsimp only at h k
  rw [D.i.app_smul,D.i.app_smul,← k,← mul_smul,← mul_smul,mul_comm x,mul_comm y,h]

def compatible (w : LineFrame D.E U) (v : LineFrame V U) (z : Γ(X,U)) : Prop :=
  D.p.app U (z • w.section₀) = b.app U v.section₀

theorem coefficient [A.IsQuasicoherent] [T.IsQuasicoherent]
    (h : IsAffineOpen U) (w : LineFrame D.E U) (v : LineFrame V U) :
    ∃ z, compatible D b w v z := by
  obtain ⟨y,g⟩ := (shortExact_map_sectionsFunctor D.short h).moduleCat_surjective_g
    (b.app U v.section₀)
  obtain ⟨z,rfl⟩ := w.at_self.2 y
  exact ⟨z,g⟩
end Presented
end

section
/-! An affine chart independent of the varying extension parameter -/
namespace Presented

structure Patch (V L : X.Modules) (U : X.Opens) where
  aff : IsAffineOpen U
  kernel : LineFrame A U
  pole : LineFrame D.E U
  quotient : LineFrame V U
  twist : LineFrame L U
  base : Pair (D.E ⊞ V) U
  left : base false = (biprod.inl : D.E ⟶ D.E ⊞ V).app U pole.section₀
  right : base true = (biprod.inr : V ⟶ D.E ⊞ V).app U quotient.section₀
  r : Γ(X,U)
  equation : D.i.app U kernel.section₀ = r • pole.section₀
  regular : Function.Injective (fun x : Γ(X,U) => r*x)

variable {L : X.Modules}

theorem patch [D.E.IsQuasicoherent] [V.IsQuasicoherent] (h : IsAffineOpen U)
    (e : LineFrame A U) (w : LineFrame D.E U) (v : LineFrame V U) (l : LineFrame L U) :
    Nonempty (Patch D V L U) := by
  obtain ⟨c,f,g⟩ := pair h w v
  obtain ⟨r,d,n⟩ := diagonal D e w
  exact ⟨⟨h,e,w,v,l,c,f,g,r,d,n⟩⟩

theorem Patch.sub [D.E.IsQuasicoherent] [V.IsQuasicoherent]
    (C : Patch D V L U) (i : O ⟶ U) (h : IsAffineOpen O) :
    Nonempty (Patch D V L O) :=
  patch D h (C.kernel.restrict i) (C.pole.restrict i)
    (C.quotient.restrict i) (C.twist.restrict i)
end Presented
end

section
/-! The actual graph of a pullback row has the desired triangular coordinates -/
namespace Presented

variable {L : X.Modules}

theorem triangle [A.IsQuasicoherent] [V.IsQuasicoherent]
    (C : Patch D V L U) {z : Γ(X,U)} (e : compatible D b C.pole C.quotient z) :
    ∃ d : Pair (D.along b).E U,
      Adapted (D.along b).i (D.along b).p C.kernel d ∧
        Triangle (embed D b) d C.base C.r z := by
  obtain ⟨s,f,g⟩ := Lift.components D b (z • C.pole.section₀) C.quotient.section₀ e
  obtain ⟨d,k,y⟩ := adapted (D.along b).short C.aff C.kernel C.quotient s g
  refine ⟨d,k,C.regular,?_,?_⟩
  · refine (embed_app D b _).trans ?_
    rw [← k.includes,Lift.first_i,Lift.last_i,C.left,C.equation,
      Hom.app_smul,map_zero,add_zero]
    rfl
  · refine (embed_app D b _).trans ?_
    rw [y,f,g,C.left,C.right,Hom.app_smul,add_comm]
    rfl

theorem patch_triangle [A.IsQuasicoherent] [T.IsQuasicoherent] [V.IsQuasicoherent]
    (C : Patch D V L U) :
    ∃ (z : Γ(X,U)) (d : Pair (D.along b).E U), compatible D b C.pole C.quotient z ∧
      Adapted (D.along b).i (D.along b).p C.kernel d ∧
        Triangle (embed D b) d C.base C.r z := by
  obtain ⟨z,e⟩ := coefficient D b C.aff C.pole C.quotient
  obtain ⟨d,p,k⟩ := triangle D b C e
  exact ⟨z,d,e,p,k⟩
end Presented
end

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
