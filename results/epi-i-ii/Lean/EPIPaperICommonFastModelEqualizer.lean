import EPIPaperICommonFastModelDistinct

/-! I, §7.1. The equalizer of the paired evaluations on every open of the contracted curve. -/

namespace EPI.Incidence.Coble.AlgebraicGerm.FastModel
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
open Scheme.IdealSheafData
open EPI.ActualNormalConnecting
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open TwoWeights.BinaryFrame
universe u
variable {K : Type u} [Field K]
open Scheme.Modules CategoryTheory.Limits MonoidalCategory
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology)
open BiranII.NativeClosedLineDiagram BiranII.NativeClosedLineSourceIso
open EPI.NativeBinaryClosedUnionHOne
variable {X Y Z C S : Scheme.{u}} {I J : X.IdealSheafData}
open TauCeti (tensorPow)
open CategoryTheory.Functor MonoidalCategory
variable (j : Y ⟶ X) {M N : X.Modules} {L : InvertibleSheaf X}

section
/-! I, §7.1. Testing equality of rational values on any open of the line. -/
variable {R : Scheme.{u}} {p q : S ⟶ R} {π : X ⟶ S} {r : R ⟶ X}
    {U : R.Opens} {V : X.Opens}

def SameValue (p q : S ⟶ R) {U : R.Opens} (s : Γ(R,U)) : Prop :=
  ∀ (a : ⊤ ≤ p ⁻¹ᵁ U) (b : ⊤ ≤ q ⁻¹ᵁ U), p.appLE U ⊤ a s = q.appLE U ⊤ b s

theorem SameValue.absent {s t : Γ(R,U)} (a : p ⁻¹ᵁ U = ⊥) :
    p.app U s = p.app U t := by
  have h : Subsingleton Γ(S,p ⁻¹ᵁ U) := by rw [a];infer_instance
  exact Subsingleton.elim _ _

theorem SameValue.from_target {ν : R ⟶ Z} (e : p ≫ ν = q ≫ ν)
    {W : Z.Opens} (t : Γ(Z,W)) : SameValue p q (ν.app W t) := by
  intro a b
  have h := (p ≫ ν).congr_appLE e W ⊤ a b
  erw [Scheme.Hom.comp_appLE p ν,Scheme.Hom.comp_appLE q ν] at h
  exact ConcreteCategory.congr_hom h t

def fixed_value (π : X ⟶ S) (V : X.Opens) (a : Γ(S,⊤)) : Γ(X,V) :=
  X.presheaf.map V.leTop.op (π.appTop a)

theorem at_fixed (e : p ≫ r ≫ π = 𝟙 _) (w : ⊤ ≤ p ⁻¹ᵁ r ⁻¹ᵁ V) (c : Γ(S,⊤)) :
    p.appLE _ ⊤ w (r.app V (fixed_value π V c)) = c := by
  let f := p ≫ r
  have h : f ≫ π = 𝟙 _ := by rw [show f = p ≫ r from rfl,Category.assoc,e]
  have m : f.appLE V ⊤ w (fixed_value π V c) = c := by
    unfold fixed_value
    erw [← ConcreteCategory.comp_apply,f.map_appLE w V.leTop.op,Scheme.Hom.appLE_eq_app]
    change f.appTop (π.appTop c) = c
    rw [← ConcreteCategory.comp_apply,← Scheme.Hom.comp_appTop,h,Scheme.Hom.id_appTop,
      ConcreteCategory.id_apply]
  dsimp only [f] at m
  erw [Scheme.Hom.comp_appLE p r] at m
  exact m
end

section
/-! I, §7.1. Constants for a pair lying in an open or missing it entirely. -/
variable {R : Scheme.{u}} {p q : S ⟶ R} {π : X ⟶ S} {r : R ⟶ X}
    {U : R.Opens} {V : X.Opens}

theorem value_eq {s t : Γ(R,U)} (h : ⊤ ≤ p ⁻¹ᵁ U)
    (w : p.appLE U ⊤ h s = p.appLE U ⊤ h t) : p.app U s = p.app U t := by
  have k := congrArg (S.presheaf.map (p ⁻¹ᵁ U).leTop.op) w
  rw [← ConcreteCategory.comp_apply,← ConcreteCategory.comp_apply,
    Scheme.Hom.appLE_map,Scheme.Hom.appLE_eq_app] at k
  exact k

theorem SameValue.prescribe [Subsingleton S] {s : Γ(R,r ⁻¹ᵁ V)}
    (h : SameValue p q s) (e : p ≫ r ≫ π = 𝟙 _) (t : q ≫ r ≫ π = 𝟙 _)
    (k : p ⁻¹ᵁ r ⁻¹ᵁ V = q ⁻¹ᵁ r ⁻¹ᵁ V) :
    ∃ c : Γ(S,⊤), on_pair p q s (r.app V (fixed_value π V c)) := by
  by_cases a : ⊤ ≤ p ⁻¹ᵁ r ⁻¹ᵁ V
  · have b := a.trans k.le
    refine ⟨p.appLE _ ⊤ a s,value_eq a ?_,value_eq b ?_⟩
    · rw [at_fixed e]
    rw [at_fixed t,h a b]
  have d : p ⁻¹ᵁ r ⁻¹ᵁ V = ⊥ := by
    refine bot_unique fun y hy => False.elim (a ?_)
    intro x _
    rwa [Subsingleton.elim x y]
  exact ⟨0,SameValue.absent d,SameValue.absent (k.symm.trans d)⟩
end

section
/-! I, §7.1. On every open the functions downstairs are exactly those on the line satisfying the two equalities of values. -/
variable {R : Scheme.{u}} {f : X ⟶ Z} {π : X ⟶ S} {ρ : R ⟶ S}
namespace Paired
variable (d : Paired f π ρ)

theorem equalizer [IsContraction f] [Subsingleton S] [IsSeparated ρ]
    {V : Z.Opens} (s : Γ(R,d.ν ⁻¹ᵁ V)) :
    (∃! t : Γ(Z,V), d.ν.app V t = s) ↔
      SameValue (d.ends 0) (d.ends 1) s ∧ SameValue (d.ends 2) (d.ends 3) s := by
  constructor
  · rintro ⟨t,rfl,_⟩
    exact ⟨SameValue.from_target (ν:=d.ν) d.first.pair _,
      SameValue.from_target (ν:=d.ν) d.last.pair _⟩
  rintro ⟨a,b⟩
  have w (i) : d.ends i ≫ d.root ≫ π = 𝟙 _ := by rw [d.base,d.rational]
  have k {i j} (h : d.ends i ≫ d.ν = d.ends j ≫ d.ν) :
      d.ends i ⁻¹ᵁ d.root ⁻¹ᵁ f ⁻¹ᵁ V = d.ends j ⁻¹ᵁ d.root ⁻¹ᵁ f ⁻¹ᵁ V :=
    congrArg (fun g => g ⁻¹ᵁ V) h
  obtain ⟨u,h⟩ := SameValue.prescribe (V:= f ⁻¹ᵁ V) a (w _) (w _) (k d.first.pair)
  obtain ⟨v,g⟩ := SameValue.prescribe (V:= f ⁻¹ᵁ V) b (w _) (w _) (k d.last.pair)
  obtain ⟨t,e,_,_⟩ := d.descend V s _ _ h g
  have := d.dominant
  have := d.closed
  have : QuasiCompact d.ν := by unfold ν; infer_instance
  exact ⟨t,e,fun y z => d.ν.app_injective V (z.trans e.symm)⟩

end Paired
end

end
end EPI.Incidence.Coble.AlgebraicGerm.FastModel
