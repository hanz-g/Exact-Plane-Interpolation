import EPINativeLinePencilOrdinaryJetOpen
import EPINativeTwoSectionPointKernel
import EPINativeCurveFinitePointAvoidance
import Mathlib.LinearAlgebra.Dimension.Free

/-! On the same two actual line pencils choose a common ordinary moving
point R₁ and its genuine first-order zero section ℓ. The chosen ℓ does
not vanish at the two prescribed marked points, and its residual support
is finite. This is the input for matching the same native pole θ. -/
namespace EPI.NativeMovingPoleSimpleSection
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MonoidalCategory TopologicalSpace
open Scheme.Modules Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry
universe u

theorem actual_native_moving_pole_simple_section
    (k : Type u) [Field k] [CharZero k] [IsAlgClosed k]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsIntegral X]
    [IsProper (X ↘ Spec (.of k))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]
    [GeometricallyConnected (X ↘ Spec (.of k))]
    (p q₀ : Spec (.of k) ⟶ X)
    (hp : p ≫ (X ↘ Spec (.of k)) = 𝟙 _)
    (hq₀ : q₀ ≫ (X ↘ Spec (.of k)) = 𝟙 _)
    (L N : InvertibleSheaf X)
    (hGen : L.IsGloballyGenerated)
    (hL : Module.finrank k Γ(L.obj,⊤) = 2)
    (hN : Module.finrank k Γ(N.obj,⊤) = 2) :
    ∃ q : Spec (.of k) ⟶ X, q ≫ (X ↘ Spec (.of k)) = 𝟙 _ ∧
      q (IsLocalRing.closedPoint k) ≠ p (IsLocalRing.closedPoint k) ∧
      q (IsLocalRing.closedPoint k) ≠ q₀ (IsLocalRing.closedPoint k) ∧
      let j := (q.ker^2).subschemeι
      let i := (q.ker^1).subschemeι
      Function.Injective (j.pullbackSectionsLE L.obj ⊤ ⊤ j.preimage_top.ge) ∧
      Function.Injective (j.pullbackSectionsLE N.obj ⊤ ⊤ j.preimage_top.ge) ∧
      ∃ l : Γ(L.obj,⊤), l ≠ 0 ∧
        i.pullbackSectionsLE L.obj ⊤ ⊤ i.preimage_top.ge l = 0 ∧
        j.pullbackSectionsLE L.obj ⊤ ⊤ j.preimage_top.ge l ≠ 0 ∧
        q (IsLocalRing.closedPoint k) ∉ L.obj.nonvanishingLocus l ∧
        p (IsLocalRing.closedPoint k) ∈ L.obj.nonvanishingLocus l ∧
        q₀ (IsLocalRing.closedPoint k) ∈ L.obj.nonvanishingLocus l ∧
        ((L.obj.nonvanishingLocus l : Set X)ᶜ).Finite := by
  let : Module.Finite k Γ(L.obj,⊤) := Module.finite_of_finrank_pos (by rw [hL]; decide)
  let : Module.Finite k Γ(N.obj,⊤) := Module.finite_of_finrank_pos (by rw [hN]; decide)
  let bL := Module.finBasisOfFinrankEq k Γ(L.obj,⊤) hL
  let bN := Module.finBasisOfFinrankEq k Γ(N.obj,⊤) hN
  have indep {V : Type u} [AddCommGroup V] [Module k V] (B : Module.Basis (Fin 2) k V) :
      ∀ c : k, B 1 ≠ c • B 0 := by
    intro c h
    have h₁ : B.coord 1 (B 1) = 1 := by simp [Module.Basis.coord_apply,Module.Basis.repr_self]
    have h₀ : B.coord 1 (B 0) = 0 := by simp [Module.Basis.coord_apply,Module.Basis.repr_self]
    have e := congrArg (B.coord 1) h
    have hR : B.coord 1 (c • B 0) = 0 :=
      ((B.coord 1).map_smul c (B 0)).trans
        ((congrArg (fun z : k => c • z) h₀).trans (smul_zero c))
    exact one_ne_zero (h₁.symm.trans (e.trans hR))
  obtain ⟨OL,hOL,_,hJetL⟩ :=
    EPI.NativeLinePencilOrdinaryJetOpen.actual_native_line_pencil_ordinary_jet_open
      k L (bL 0) (bL 1) (bL.ne_zero 0) (indep bL)
  obtain ⟨ON,hON,_,hJetN⟩ :=
    EPI.NativeLinePencilOrdinaryJetOpen.actual_native_line_pencil_ordinary_jet_open
      k N (bN 0) (bN 1) (bN.ne_zero 0) (indep bN)
  obtain ⟨hVP,sP,hsP,hKP⟩ :=
    EPI.NativeTwoSectionPointKernel.actual_native_two_section_point_kernel k L hGen hL p hp
  obtain ⟨hVQ,sQ,hsQ,hKQ⟩ :=
    EPI.NativeTwoSectionPointKernel.actual_native_two_section_point_kernel k L hGen hL q₀ hq₀
  have hOffP : p (IsLocalRing.closedPoint k) ∉ L.obj.nonvanishingLocus sP :=
    (hVP sP).mp ((hKP sP).mpr ⟨1,one_smul k sP⟩)
  have hOffQ : q₀ (IsLocalRing.closedPoint k) ∉ L.obj.nonvanishingLocus sQ :=
    (hVQ sQ).mp ((hKQ sQ).mpr ⟨1,one_smul k sQ⟩)
  have hGeneric (O : X.Opens) (hO : O ≠ ⊥) : genericPoint X ∈ O := by
    obtain ⟨x,hx⟩ := (TopologicalSpace.Opens.ne_bot_iff_nonempty O).mp hO
    let : Nonempty O := ⟨⟨x,hx⟩⟩
    exact Scheme.genericPoint_mem O
  let OP := L.obj.nonvanishingLocus sP
  let OQ := L.obj.nonvanishingLocus sQ
  have hOP : OP ≠ ⊥ := fun h => hsP ((Scheme.Modules.nonvanishingLocus_eq_bot_iff sP).mp h)
  have hOQ : OQ ≠ ⊥ := fun h => hsQ ((Scheme.Modules.nonvanishingLocus_eq_bot_iff sQ).mp h)
  let O : X.Opens := (OL ⊓ ON) ⊓ (OP ⊓ OQ)
  have hη : genericPoint X ∈ O := ⟨⟨hGeneric OL hOL,hGeneric ON hON⟩,
    ⟨hGeneric OP hOP,hGeneric OQ hOQ⟩⟩
  have hO : O ≠ ⊥ := fun h => (show genericPoint X ∈ (⊥ : X.Opens) from h ▸ hη)
  obtain ⟨q,hq,hqO,_⟩ :=
    EPI.NativeCurveFinitePointAvoidance.actual_native_curve_rational_point_avoid_finite
      k O hO (∅ : Finset X) (by simp)
  have hqP : q (IsLocalRing.closedPoint k) ∈ L.obj.nonvanishingLocus sP := hqO.2.1
  have hqQ : q (IsLocalRing.closedPoint k) ∈ L.obj.nonvanishingLocus sQ := hqO.2.2
  have hnp : q (IsLocalRing.closedPoint k) ≠ p (IsLocalRing.closedPoint k) :=
    fun e => hOffP (e ▸ hqP)
  have hnq : q (IsLocalRing.closedPoint k) ≠ q₀ (IsLocalRing.closedPoint k) :=
    fun e => hOffQ (e ▸ hqQ)
  let j := (q.ker^2).subschemeι
  have basisInj (A : X.Modules) (B : Module.Basis (Fin 2) k Γ(A,⊤))
      (hP : ∀ a b : k, j.pullbackSectionsLE A ⊤ ⊤ j.preimage_top.ge
        (a • B 0 + b • B 1) = 0 → a = 0 ∧ b = 0) :
      Function.Injective (j.pullbackSectionsLE A ⊤ ⊤ j.preimage_top.ge) := by
    let e := j.pullbackSectionsLE A ⊤ ⊤ j.preimage_top.ge
    have hzero (z : Γ(A,⊤)) (hz : e z = 0) : z = 0 := by
      have hRep : z = B.repr z 0 • B 0 + B.repr z 1 • B 1 := by
        simpa only [Fin.sum_univ_two] using (B.sum_repr z).symm
      have hRepEval : e (B.repr z 0 • B 0 + B.repr z 1 • B 1) = 0 :=
        (congrArg e hRep).symm.trans hz
      have hh := hP (B.repr z 0) (B.repr z 1) hRepEval
      rw [hRep,hh.1,hh.2,zero_smul,zero_smul,add_zero]
    intro x y h
    apply sub_eq_zero.mp
    apply hzero
    exact (map_sub e x y).trans (sub_eq_zero.mpr h)
  have hEL := basisInj L.obj bL (hJetL q hqO.1.1)
  have hEN := basisInj N.obj bN (hJetN q hqO.1.2)
  obtain ⟨hVR,l,hl,hKR⟩ :=
    EPI.NativeTwoSectionPointKernel.actual_native_two_section_point_kernel k L hGen hL q hq
  have h1 : (q.ker^1).subschemeι.pullbackSectionsLE L.obj ⊤ ⊤
      (q.ker^1).subschemeι.preimage_top.ge l = 0 :=
    (hKR l).mpr ⟨1,one_smul k l⟩
  have h2 : j.pullbackSectionsLE L.obj ⊤ ⊤ j.preimage_top.ge l ≠ 0 := by
    intro h
    exact hl (hEL (h.trans (map_zero
      (j.pullbackSectionsLE L.obj ⊤ ⊤ j.preimage_top.ge)).symm))
  have hOffR := (hVR l).mp h1
  have hScale (s : Γ(L.obj,⊤)) (c : k) (hc : c ≠ 0) :
      L.obj.nonvanishingLocus (c • s) = L.obj.nonvanishingLocus s := by
    let a := baseRingToGlobalSections k X c
    have hu : IsUnit a := (isUnit_iff_ne_zero.mpr hc).map (baseRingToGlobalSections k X)
    have he : c • s = a • s := Scheme.Modules.base_smul_globalSections k X L.obj c s
    calc
      _ = L.obj.nonvanishingLocus (a • s) :=
        congrArg (fun t : Γ(L.obj,⊤) => L.obj.nonvanishingLocus t) he
      _ = X.basicOpen a ⊓ L.obj.nonvanishingLocus s := Scheme.Modules.nonvanishingLocus_smul a s
      _ = _ := by rw [X.basicOpen_of_isUnit hu,top_inf_eq]
  have hlP : p (IsLocalRing.closedPoint k) ∈ L.obj.nonvanishingLocus l := by
    by_contra hn
    obtain ⟨c,hc⟩ := (hKP l).mp ((hVP l).mpr hn)
    have hcne : c ≠ 0 := fun h => hl (hc.symm.trans (by rw [h,zero_smul]))
    have hEq : L.obj.nonvanishingLocus l = OP :=
      (congrArg (fun t : Γ(L.obj,⊤) => L.obj.nonvanishingLocus t) hc.symm).trans
        (hScale sP c hcne)
    exact hOffR (hEq.symm ▸ hqP)
  have hlQ : q₀ (IsLocalRing.closedPoint k) ∈ L.obj.nonvanishingLocus l := by
    by_contra hn
    obtain ⟨c,hc⟩ := (hKQ l).mp ((hVQ l).mpr hn)
    have hcne : c ≠ 0 := fun h => hl (hc.symm.trans (by rw [h,zero_smul]))
    have hEq : L.obj.nonvanishingLocus l = OQ :=
      (congrArg (fun t : Γ(L.obj,⊤) => L.obj.nonvanishingLocus t) hc.symm).trans
        (hScale sQ c hcne)
    exact hOffR (hEq.symm ▸ hqQ)
  have hFin := (EPI.NativeCurveFinitePointAvoidance.actual_native_line_nonzero_section_finite_zero_support
    k L l hl).1
  exact ⟨q,hq,hnp,hnq,hEL,hEN,l,hl,h1,h2,hOffR,hlP,hlQ,hFin⟩

end
end EPI.NativeMovingPoleSimpleSection
