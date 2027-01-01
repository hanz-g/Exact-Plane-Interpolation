import EPIPaperICommonFastModelSteinModel
import TauCeti.AlgebraicGeometry.LineBundle.Twisted.Sections

/-! I, §7.1. Every function on the nonvanishing open lifts when the positive powers of the section lift. -/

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
/-! I, §7.1. Positive powers of a section commute with arbitrary pullback. -/
theorem pull_power (M : X.Modules) (n : ℕ) :
    ∃ w : (Scheme.Modules.pullback j).obj (tensorPow M (n+1)) ≅
          tensorPow ((Scheme.Modules.pullback j).obj M) (n+1),
      ∀ (U : X.Opens) (s : Γ(M,U)),
        w.hom.app (j ⁻¹ᵁ U) (j.pullbackSections _ U (tensorPowSection s (n+1))) =
          tensorPowSection (j.pullbackSections M U s) (n+1) := by
  let P := Scheme.Modules.pullback j
  induction n with
  | zero =>
    refine ⟨P.mapIso (ρ_ M) ≪≫ (ρ_ (P.obj M)).symm, ?_⟩
    intro U s
    change (ρ_ (P.obj M)).inv.app _ ((P.map (ρ_ M).hom).app _
      (j.pullbackSections (M ⊗ 𝟙_ X.Modules) U (tmulRight M (1 : Γ(X,U)) s))) = _
    dsimp only [P]
    rw [j.pullbackSections_naturality (M ⊗ 𝟙_ X.Modules) U (ρ_ M).hom,rightUnitor_hom_app_tmulRight,one_smul]
    exact rightUnitor_inv_app_eq_tmulRight _ _
  | succ n h =>
    obtain ⟨w,k⟩ := h
    refine ⟨(Functor.Monoidal.μIso P M (tensorPow M (n+1))).symm ≪≫
      whiskerLeftIso (P.obj M) w,?_⟩
    intro U s
    change (P.obj M ◁ w.hom).app _ ((Functor.OplaxMonoidal.δ P M _).app _
      (j.pullbackSections (M ⊗ tensorPow M (n+1)) U (tmulRight M (tensorPowSection s (n+1)) s))) = _
    dsimp only [P]
    rw [tmulRight_apply,j.δ_app_pullbackSections_μ,← tmulRight_apply,whiskerLeft_app_tmulRight,k]
    rfl
end

section
/-! I, §7.1. Lift tensor powers up to the canonical comparison. -/
/-- Lifting all sufficiently positive powers gives the needed lifting of
functions on each chart, even when the chart is not affine. -/
def Lifts (M : X.Modules) : Prop := Function.Surjective (j.pullbackSections M ⊤)

theorem Lifts.change {j : Y ⟶ X} (e : M ≅ N) (h : Lifts j M) : Lifts j N := by
  let w := (Scheme.Modules.pullback j).mapIso e
  intro t
  obtain ⟨v,r⟩ := h (w.inv.app _ t)
  refine ⟨e.hom.app _ v,?_⟩
  rw [← j.pullbackSections_naturality M ⊤ e.hom,r]
  change w.hom.app _ (w.inv.app _ t) = t
  rw [← ConcreteCategory.comp_apply,← Hom.comp_app,Iso.inv_hom_id,Hom.id_app]
  rfl

theorem Lifts.lift_power {j : Y ⟶ X} {n : ℕ} (s : Γ(M,⊤))
    (h : Lifts j (tensorPow M (n+1))) :
    ∃ v : (Scheme.Modules.pullback j).obj (tensorPow M (n+1)) ≅
         tensorPow ((Scheme.Modules.pullback j).obj M) (n+1),
      v.hom.app ⊤ (j.pullbackSections _ ⊤ (tensorPowSection s (n+1))) =
        tensorPowSection (j.pullbackSections M ⊤ s) (n+1) ∧
      Function.Surjective fun u : Γ(tensorPow M (n+1),⊤) =>
        v.hom.app ⊤ (j.pullbackSections _ ⊤ u) := by
  obtain ⟨v,w⟩ := pull_power j M n
  exact ⟨v,w ⊤ s,(ConcreteCategory.bijective_of_isIso (v.hom.app ⊤)).surjective.comp h⟩
end

section
/-! I, §7.1. Comparison of a ratio on any non-vanishing open and its restriction. -/
variable {O : X.Opens} {P : Y.Modules}

theorem on_restriction (e : (Scheme.Modules.pullback j).obj M ≅ P)
    (O : X.Opens) (s : Γ(M,⊤)) :
    P.presheaf.map (j ⁻¹ᵁ O).leTop.op (e.hom.app ⊤ (j.pullbackSections M ⊤ s)) =
      e.hom.app (j ⁻¹ᵁ O) (j.pullbackSections M O (M.presheaf.map O.leTop.op s)) := by
  refine (e.hom.mapPresheaf.naturality_apply (j ⁻¹ᵁ O).leTop.op (j.pullbackSections M ⊤ s)).symm.trans ?_
  exact congrArg (e.hom.app (j ⁻¹ᵁ O)) (j.pullbackSections_restrict M ⊤ O.leTop s)

theorem on_multiple (e : (Scheme.Modules.pullback j).obj M ≅ P)
    (O : X.Opens) (s v : Γ(M,⊤)) (r : Γ(X,O))
    (h : M.presheaf.map O.leTop.op v = r • M.presheaf.map O.leTop.op s) :
    P.presheaf.map (j ⁻¹ᵁ O).leTop.op (e.hom.app ⊤ (j.pullbackSections M ⊤ v)) =
      (j.app O r) • P.presheaf.map (j ⁻¹ᵁ O).leTop.op
        (e.hom.app ⊤ (j.pullbackSections M ⊤ s)) := by
  rw [on_restriction,on_restriction,h,map_smulₛₗ]
  exact e.hom.app_smul _ _
end

section
/-! I, §7.1. Clear a regular function on a chart with a positive power of its defining section. -/
variable {P : InvertibleSheaf Y}

theorem clear_function [CompactSpace Y] [QuasiSeparatedSpace Y] {V : Y.Opens}
    (s : Γ(P.obj,⊤)) (e : V = P.obj.nonvanishingLocus s) (f : Γ(Y,V)) :
    ∃ (n : ℕ) (v : Γ(tensorPow P.obj (n+1),⊤)),
      (tensorPow P.obj (n+1)).presheaf.map V.leTop.op v =
        f • (tensorPow P.obj (n+1)).presheaf.map V.leTop.op (tensorPowSection s (n+1)) := by
  subst V
  obtain ⟨m,⟨v,h⟩,hm⟩ := ((eventually_exists_map_eq_smul_tensorPowSection
    (U:=⊤) (by simpa using isCompact_univ) (by simpa using isQuasiSeparated_univ) s f).and
      (Filter.eventually_gt_atTop 0)).exists
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  refine ⟨n,v,?_⟩
  rw [map_tensorPowSection]
  exact h

theorem pow_frame {V : Y.Opens} (s : Γ(P.obj,⊤))
    (e : V = P.obj.nonvanishingLocus s) (n : ℕ) :
    Function.Bijective fun r : Γ(Y,V) =>
      r • (tensorPow P.obj (n+1)).presheaf.map V.leTop.op (tensorPowSection s (n+1)) := by
  have a : V ≤ (tensorPow P.obj (n+1)).nonvanishingLocus
      ((tensorPow P.obj (n+1)).presheaf.map V.leTop.op (tensorPowSection s (n+1))) := by
    rw [nonvanishingLocus_map,nonvanishingLocus_tensorPowSection _ (Nat.succ_pos _),← e,inf_idem]
  exact ⟨injective_smul_of_le_nonvanishingLocus a,surjective_smul_of_le_nonvanishingLocus a⟩
end

section
/-! I, §7.1. On the complement of a section, every function lifts as a quotient. -/
theorem lift_regular [CompactSpace Y] [QuasiSeparatedSpace Y]
    (L : InvertibleSheaf X) (s : Γ(L.obj,⊤))
    (a : ∀ n : ℕ, Lifts j (tensorPow L.obj (n+1))) :
    Function.Surjective (j.app (L.obj.nonvanishingLocus s)) := by
  let O := L.obj.nonvanishingLocus s
  let Q := (InvertibleSheaf.pullback j).obj L
  let t : Γ(Q.obj,⊤) := j.pullbackSections L.obj ⊤ s
  have e : j ⁻¹ᵁ O = Q.obj.nonvanishingLocus t := (j.nonvanishingLocus_pullbackSections s).symm
  intro f
  obtain ⟨n,w,b⟩ := clear_function (P:=Q) t e f
  obtain ⟨v,g,u⟩ := Lifts.lift_power s (a n)
  obtain ⟨z,k⟩ := u w
  obtain ⟨r,h⟩ := (pow_frame (P:=L) s rfl n).surjective
    ((tensorPow L.obj (n+1)).presheaf.map O.leTop.op z)
  refine ⟨r,(pow_frame (P:=Q) t e n).injective ?_⟩
  have m := on_multiple j v O (tensorPowSection s (n+1)) z r h.symm
  change v.hom.app ⊤ (j.pullbackSections _ ⊤ z) = w at k
  rw [g,k] at m
  exact m.symm.trans b
end

end
end EPI.Incidence.Coble.AlgebraicGerm.FastModel
