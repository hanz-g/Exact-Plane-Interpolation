import EPINativeCurveResidueWedge
import EPIPaperIPencilZeros

/-! Actual base-point-free rank-two pencils. Unlike a pencil with a
nowhere-zero reference, the two sections may each vanish: the original
second motion has a prescribed zero at its selected Cartier point,
while its original transverse partner does not. A nonzero determinant
in one canonical residue fibre makes the determinant zero locus finite,
and at each of those actual points no common zero suffices. -/
namespace EPI.NativeCurveBasepointFreePencil
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Filter
open Scheme.Modules
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry
universe u

theorem actual_native_curve_basepoint_free_pencil
    (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    [IsIntegral X] [IsProper (X ↘ Spec (.of k))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]
    (V : FiniteLocallyFreeSheaf.FixedRank X 2)
    (s t : Γ(V.obj.obj,⊤)) :
    let M : X.Modules := V.obj.obj
    let m : Fin 2 → Γ(M,⊤) := Fin.cases s (fun _ => t)
    let residueWedgeZero : X → Prop := fun x =>
      let f := X.fromSpecResidueField x
      let N := (Scheme.Modules.pullback f).obj M
      N.exteriorPowerMk (R := (Spec (X.residueField x)).sheaf)
        (op (⊤ : (Spec (X.residueField x)).Opens))
        (fun i => f.pullbackSectionsLE M ⊤ ⊤ f.preimage_top.ge (m i)) = 0
    (∀ x : X, (X.fromSpecResidueField x).pullbackSectionsLE M ⊤ ⊤
      (X.fromSpecResidueField x).preimage_top.ge s ≠ 0 ∨
      (X.fromSpecResidueField x).pullbackSectionsLE M ⊤ ⊤
        (X.fromSpecResidueField x).preimage_top.ge t ≠ 0) →
    (∃ x, ¬ residueWedgeZero x) →
    ∀ᶠ c : k in cofinite, ∀ x : X,
      (X.fromSpecResidueField x).pullbackSectionsLE M ⊤ ⊤
        (X.fromSpecResidueField x).preimage_top.ge (s + c • t) ≠ 0 := by
  classical
  let M : X.Modules := V.obj.obj
  let m : Fin 2 → Γ(M,⊤) := Fin.cases s (fun _ => t)
  let residueWedgeZero : X → Prop := fun x =>
    let f := X.fromSpecResidueField x
    let N := (Scheme.Modules.pullback f).obj M
    N.exteriorPowerMk (R := (Spec (X.residueField x)).sheaf)
      (op (⊤ : (Spec (X.residueField x)).Opens))
      (fun i => f.pullbackSectionsLE M ⊤ ⊤ f.preimage_top.ge (m i)) = 0
  change (∀ x : X, (X.fromSpecResidueField x).pullbackSectionsLE M ⊤ ⊤
      (X.fromSpecResidueField x).preimage_top.ge s ≠ 0 ∨
      (X.fromSpecResidueField x).pullbackSectionsLE M ⊤ ⊤
        (X.fromSpecResidueField x).preimage_top.ge t ≠ 0) →
    (∃ x, ¬ residueWedgeZero x) →
    ∀ᶠ c : k in cofinite, ∀ x : X,
      (X.fromSpecResidueField x).pullbackSectionsLE M ⊤ ⊤
        (X.fromSpecResidueField x).preimage_top.ge (s + c • t) ≠ 0
  intro hs hDet
  have hFin : {x | residueWedgeZero x}.Finite :=
    EPI.NativeCurveResidueWedge.actual_native_rank_two_finite_residue_wedge_zeros k V m hDet
  have hLocal (x : X) :
      (∀ c : k, (X.fromSpecResidueField x).pullbackSectionsLE M ⊤ ⊤
        (X.fromSpecResidueField x).preimage_top.ge (s+c • t) = 0 →
          residueWedgeZero x) ∧
      (∀ᶠ c : k in cofinite, (X.fromSpecResidueField x).pullbackSectionsLE M ⊤ ⊤
        (X.fromSpecResidueField x).preimage_top.ge (s+c • t) ≠ 0) := by
    let Y := Spec (X.residueField x)
    let f : Y ⟶ X := X.fromSpecResidueField x
    let N : Y.Modules := (Scheme.Modules.pullback f).obj M
    let htop : (⊤ : Y.Opens) ≤ f ⁻¹ᵁ (⊤ : X.Opens) := f.preimage_top.ge
    let ev := f.pullbackSectionsLE M ⊤ ⊤ htop
    let a : k →+* Γ(Y,⊤) := (f.appLE ⊤ ⊤ htop).hom.comp (baseRingToGlobalSections k X)
    let : Module k Γ(N,⊤) := Module.compHom _ a
    have hEv (c : k) : ev (s+c • t) = ev s+c • ev t :=
      (map_add ev _ _).trans (congrArg (ev s + ·)
        ((congrArg ev (Scheme.Modules.base_smul_globalSections k X M c t)).trans
          (ev.map_smulₛₗ _ _)))
    refine ⟨?_,?_⟩
    · intro c h
      have hz : ev s + c • ev t = 0 := (hEv c).symm.trans h
      have he : ev s = -(a c • ev t) := eq_neg_of_add_eq_zero_left hz
      have he' : ev s = (-a c) • ev t := he.trans (neg_smul _ _).symm
      let W : Y.Modules := (SheafOfModules.exteriorPower Y.sheaf 2).obj N
      let G : (Γ(N,⊤)) [⋀^Fin 2]→ₗ[Γ(Y,⊤)] Γ(W,⊤) :=
        N.exteriorPowerAlternatingMap (R := Y.sheaf) 2 (op (⊤ : Y.Opens))
      let b : Fin 2 → Γ(N,⊤) := fun _ => ev t
      have hb : G b = 0 := G.map_eq_zero_of_eq b (i := 0) (j := 1) rfl (by decide)
      have hpair : (fun i : Fin 2 => ev (m i)) =
          Function.update b 0 ((-a c) • ev t) := by
        funext i
        fin_cases i
        · simpa [m,b] using he'
        · have hOne : m (1 : Fin 2) = t := rfl
          simp [hOne,b]
      change N.exteriorPowerMk (R := Y.sheaf) (op (⊤ : Y.Opens))
        (fun i => ev (m i)) = 0
      have h₁ : N.exteriorPowerMk (R := Y.sheaf) (op (⊤ : Y.Opens))
          (fun i => ev (m i)) = G (fun i => ev (m i)) :=
        (SheafOfModules.exteriorPowerAlternatingMap_apply
          (R := Y.sheaf) N 2 (op (⊤ : Y.Opens)) _).symm
      have h₂ : G (fun i => ev (m i)) = G (Function.update b 0 ((-a c) • ev t)) :=
        congrArg (fun u : Fin 2 → Γ(N,⊤) => G u) hpair
      have h₃ : G (Function.update b 0 ((-a c) • ev t)) =
          (-a c) • G (Function.update b 0 (ev t)) :=
        G.map_update_smul b 0 (-a c) (ev t)
      have hUpdate : Function.update b 0 (ev t) = b := Function.update_eq_self 0 b
      have h₄ : (-a c) • G (Function.update b 0 (ev t)) = 0 :=
        (congrArg (fun u : Fin 2 → Γ(N,⊤) => (-a c) • G u) hUpdate).trans
          ((congrArg (fun z : Γ(W,⊤) => (-a c) • z) hb).trans (smul_zero _))
      exact h₁.trans (h₂.trans (h₃.trans h₄))
    · have hAvoid : ∀ᶠ c : k in cofinite, ev s + c • ev t ≠ 0 :=
        EPI.MovingZero.avoid_one (show ev s ≠ 0 ∨ ev t ≠ 0 from hs x)
      filter_upwards [hAvoid] with c hc
      change ev (s+c • t) ≠ 0
      exact fun h => hc ((hEv c).symm.trans h)
  have hCof : ∀ᶠ c : k in cofinite, ∀ x ∈ hFin.toFinset,
      (X.fromSpecResidueField x).pullbackSectionsLE M ⊤ ⊤
        (X.fromSpecResidueField x).preimage_top.ge (s+c • t) ≠ 0 :=
    (eventually_all_finset hFin.toFinset).mpr (fun x _ => (hLocal x).2)
  filter_upwards [hCof] with c hc
  intro x hz
  exact hc x (hFin.mem_toFinset.mpr ((hLocal x).1 c hz)) hz

end
end EPI.NativeCurveBasepointFreePencil
