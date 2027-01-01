import EPINativeAuxiliaryPolePresentationForIso
import EPINativePoleAlongDoubleJetInjective
import EPINativeProjectedKernelDoublePointBijective
import EPINativeDegreeNineThreePQuotientLineEval
import TauCeti.AlgebraicGeometry.Cohomology.Genus.GeometricallyIntegral
/-! The actual retained pole row for supplied full triple θ and supplied
ordinary point R₁ on the same marked curve. Unlike the earlier
existential, neither θ nor R₁ is chosen here. The two native injections
are exactly the ones constructed with the matched ℓ,y,θ. -/
namespace EPI.NativeFixedPoleDoublePoint
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MonoidalCategory
open Scheme.Modules Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology)
open scoped AlgebraicGeometry
universe u

theorem actual_native_fixed_pole_double_point
    (k : Type u) [Field k] [CharZero k] [IsAlgClosed k]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsIntegral X]
    [IsProper (X ↘ Spec (.of k))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]
    [GeometricallyConnected (X ↘ Spec (.of k))]
    (M : InvertibleSheaf X) (hm : M.eulerDegree k = 9)
    (hg : Module.finrank k (Cohomology (InvertibleSheaf.trivial X).obj 1) = 2)
    (p q₀ q : Spec (.of k) ⟶ X)
    (hp : p ≫ (X ↘ Spec (.of k)) = 𝟙 _)
    (hq₀ : q₀ ≫ (X ↘ Spec (.of k)) = 𝟙 _)
    (hq : q ≫ (X ↘ Spec (.of k)) = 𝟙 _)
    (hnp : q (IsLocalRing.closedPoint k) ≠ p (IsLocalRing.closedPoint k))
    (hnq : q (IsLocalRing.closedPoint k) ≠ q₀ (IsLocalRing.closedPoint k))
    (hD : (p.ker^3).IsEffectiveCartier) (hE : (q₀.ker^3).IsEffectiveCartier)
    (hd : hD.toInvertibleSheaf.eulerDegree k = -3)
    (he : hE.toInvertibleSheaf.eulerDegree k = -3)
    (hDE : (p.ker^3).comap (q₀.ker^3).subschemeι = ⊤)
    (θ : (Scheme.Modules.pullback (q₀.ker^3).subschemeι).obj M.obj ≅
      (Scheme.Modules.pullback (q₀.ker^3).subschemeι).obj hE.toInvertibleSheaf.dual.obj)
    (hL : Function.Injective ((q.ker^2).subschemeι.pullbackSectionsLE
      hE.toInvertibleSheaf.dual.obj ⊤ ⊤ (q.ker^2).subschemeι.preimage_top.ge))
    (hK : Function.Injective ((q.ker^2).subschemeι.pullbackSectionsLE
      ((M.obj ⊗ (p.ker^3).sheaf) ⊗ (q₀.ker^3).sheaf) ⊤ ⊤
        (q.ker^2).subschemeι.preimage_top.ge)) :
    let D := p.ker^3
    let E := q₀.ker^3
    let e := E.subschemeι
    let F := Scheme.Modules.pullback e
    let L := hE.toInvertibleSheaf.dual
    let Q : X.Modules := (pushforward e).obj (F.obj L.obj)
    let uL : L.obj ⟶ Q := (pullbackPushforwardAdjunction e).unit.app L.obj
    ∃ (eA : L.obj ⊗ E.sheaf ≅ (𝟙_ X.Modules))
      (w : (eA.inv ≫ (L.obj ◁ E.sheafι ≫ (ρ_ L.obj).hom)) ≫ uL = 0)
      (hS : (ShortComplex.mk (eA.inv ≫ (L.obj ◁ E.sheafι ≫ (ρ_ L.obj).hom)) uL w).ShortExact),
      let pole : EPI.ExtRow (SheafOfModules.unit X.ringCatSheaf) Q :=
        ⟨L.obj, eA.inv ≫ (L.obj ◁ E.sheafι ≫ (ρ_ L.obj).hom), uL, w, hS⟩
      let b : M.obj ⟶ Q := (pullbackPushforwardAdjunction e).unit.app M.obj ≫
        (pushforward e).map θ.hom
      let R := pole.along b
      Function.Surjective (fun y : Γ(M.obj ⊗ D.sheaf,⊤) =>
        b.app ⊤ ((M.obj ◁ D.sheafι ≫ (ρ_ M.obj).hom).app ⊤ y)) ∧
      let J := q.ker^2
      let j := J.subschemeι
      let _ : J.subscheme.Over (Spec (.of k)) := ⟨j ≫ (X ↘ Spec (.of k))⟩
      let _ : Module k Γ(R.E,⊤) := Scheme.Modules.globalSectionsBaseModule k X R.E
      ∃ B₀ : Submodule k Γ(R.E,⊤),
        Module.Finite k Γ(R.E,⊤) ∧ Module.Finite k B₀ ∧
        (∀ x : Γ(R.E,⊤), x ∈ B₀ ↔
          ((Scheme.Modules.pullback D.subschemeι).map R.p).app ⊤
            (D.subschemeι.pullbackSectionsLE R.E ⊤ ⊤ D.subschemeι.preimage_top.ge x) = 0) ∧
        Module.finrank k B₀ = 4 ∧
        Module.Finite k Γ((Scheme.Modules.pullback j).obj R.E,⊤) ∧
        Module.finrank k Γ((Scheme.Modules.pullback j).obj R.E,⊤) = 4 ∧
        Function.Bijective (fun x : B₀ =>
          j.pullbackSectionsLE R.E ⊤ ⊤ j.preimage_top.ge x.val) := by
  let f := X ↘ Spec (.of k)
  let : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  let : IsSeparated f := inferInstanceAs (IsSeparated (X ↘ Spec (.of k)))
  let : IsClosedImmersion p := p.isClosedImmersion_of_comp_eq_id hp
  let : IsClosedImmersion q₀ := q₀.isClosedImmersion_of_comp_eq_id hq₀
  let D := p.ker^3
  let E := q₀.ker^3
  let e := E.subschemeι
  let F := Scheme.Modules.pullback e
  let L := hE.toInvertibleSheaf.dual
  let Q : X.Modules := (pushforward e).obj (F.obj L.obj)
  let uL : L.obj ⟶ Q := (pullbackPushforwardAdjunction e).unit.app L.obj
  obtain ⟨eA,w,hS,hBEval,hObs⟩ :=
    EPI.NativeAuxiliaryPolePresentationForIso.actual_native_genus_two_auxiliary_pole_presentation_for_iso
      k hg M hm q₀ D hD hE hd he hDE θ
  let a : (𝟙_ X.Modules) ⟶ L.obj := eA.inv ≫ (L.obj ◁ E.sheafι ≫ (ρ_ L.obj).hom)
  let pole : EPI.ExtRow (SheafOfModules.unit X.ringCatSheaf) Q := ⟨L.obj,a,uL,w,hS⟩
  let b : M.obj ⟶ Q := (pullbackPushforwardAdjunction e).unit.app M.obj ≫
    (pushforward e).map θ.hom
  let R := pole.along b
  let U : X.Modules := SheafOfModules.unit X.ringCatSheaf
  let : Module k (Cohomology U 0) := Scheme.Modules.cohomologyBaseModule k X U 0
  let : Module k (Cohomology U 1) := Scheme.Modules.cohomologyBaseModule k X U 1
  let : GeometricallyIntegral f := inferInstance
  have hO₀ : Module.finrank k (Cohomology (InvertibleSheaf.trivial X).obj 0) = 1 :=
    finrank_cohomology_zero_trivial_eq_one_of_geometricallyIntegral k
  have hUnit₀ : Module.finrank k Γ(U,⊤) = 1 := by
    let g : Cohomology (InvertibleSheaf.trivial X).obj 0 ≃ₗ[k] Cohomology U 0 :=
      trivialCohomologyBaseLinearEquiv k X 0
    let h := cohomologyZeroBaseLinearEquiv k X U
    exact (g.finrank_eq.trans h.finrank_eq).symm.trans hO₀
  have hUnit₁ : Module.finrank k (Cohomology U 1) = 2 :=
    (trivialCohomologyBaseLinearEquiv k X 1).finrank_eq.symm.trans hg
  obtain ⟨_,hM₀,hTw₀,_⟩ := EPI.Incidence.Coble.SectionCurve.actual_degree_nine_threeP_quotient_line_eval
    k M hm hg D hD hd
  have hFour : EPI.NativeProjectedClosedJet.FourData k R.E M.obj D R.p :=
    EPI.NativeProjectedClosedJet.actual_native_projected_closed_jet_four
      k U R.E M D R.i R.p R.w R.short hObs hUnit₀ hUnit₁ hM₀ hTw₀
  let J := q.ker^2
  let j := J.subschemeι
  let : IsClosedImmersion q := q.isClosedImmersion_of_comp_eq_id hq
  have supportPoint (s : Spec (.of k) ⟶ X) [IsClosedImmersion s]
      (n : ℕ) (hn : n ≠ 0) :
      ((s.ker^n).support : Set X) = {s (IsLocalRing.closedPoint k)} := by
    let z := s (IsLocalRing.closedPoint k)
    have hR : Set.range s = ({z} : Set X) :=
      Set.range_eq_singleton (fun x => congrArg s (Subsingleton.elim x (IsLocalRing.closedPoint k)))
    have hClosed : IsClosed ({z} : Set X) := hR ▸ s.isClosedEmbedding.isClosed_range
    rw [support_pow _ n hn,Scheme.Hom.support_ker,hR,hClosed.closure_eq]
  have disjComap (s : Spec (.of k) ⟶ X) [IsClosedImmersion s]
      (hs : q (IsLocalRing.closedPoint k) ≠ s (IsLocalRing.closedPoint k)) :
      (s.ker^3).comap j = ⊤ := by
    let A := s.ker^3
    have hAS : (A.support : Set X) = {s (IsLocalRing.closedPoint k)} :=
      supportPoint s 3 (by decide)
    have hJS : (J.support : Set X) = {q (IsLocalRing.closedPoint k)} :=
      supportPoint q 2 (by decide)
    have hSup : A ⊔ J = ⊤ := by
      rw [sup_eq_top_iff_disjoint_support,disjoint_iff]
      apply bot_unique
      intro u hu
      have h₁ : u ∈ (A.support : Set X) := hu.1
      have h₂ : u ∈ (J.support : Set X) := hu.2
      rw [hAS,Set.mem_singleton_iff] at h₁
      rw [hJS,Set.mem_singleton_iff] at h₂
      exact (hs (h₂.symm.trans h₁)).elim
    have hJbot : J.comap j = ⊥ := (J.le_ker_iff_comap_eq_bot j).mp J.ker_subschemeι.ge
    have h := congrArg (fun C : X.IdealSheafData => C.comap j) hSup
    simpa only [comap_sup,hJbot,sup_bot_eq,comap_top] using h
  have hDJ : D.comap j = ⊤ := disjComap p hnp
  have hEJ : E.comap j = ⊤ := disjComap q₀ hnq
  have hInj := EPI.NativePoleAlongDoubleJetInjective.actual_native_pole_along_projected_kernel_double_jet_injective
    k D E hD hE hDE M L a w hS θ j hDJ hEJ hL hK
  have hB := EPI.NativeProjectedClosedJet.actual_native_projected_kernel_double_point_bijective
    k M R D q hq hFour hInj
  exact ⟨eA,w,hS,hBEval,hB⟩

end
end EPI.NativeFixedPoleDoublePoint
