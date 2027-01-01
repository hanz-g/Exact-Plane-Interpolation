import EPINativeLinePencilOrdinaryOpen
import EPINativeLinePencilDoubleJet

/-! The actual ordinary locus of a line pencil retains its full open:
every rational point in that same open gives native spatial double-jet
coefficient injectivity. This is stronger than the previous existential
common-point theorem, and allows actual finite point avoidance. -/
namespace EPI.NativeLinePencilOrdinaryJetOpen
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open Scheme.Modules Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry
universe u

theorem actual_native_line_pencil_ordinary_jet_open
    (k : Type u) [Field k] [CharZero k] [IsAlgClosed k]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsIntegral X]
    [IsProper (X ↘ Spec (.of k))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]
    [GeometricallyConnected (X ↘ Spec (.of k))]
    (L : InvertibleSheaf X)
    (s₀ s₁ : Γ(L.obj,⊤))
    (hs₀ : s₀ ≠ 0) (hs : ∀ c : k, s₁ ≠ c • s₀) :
    ∃ O : X.Opens, O ≠ ⊥ ∧ O ≤ L.obj.nonvanishingLocus s₀ ∧
      ∀ q : Spec (.of k) ⟶ X, q (IsLocalRing.closedPoint k) ∈ O →
        let j := (q.ker^2).subschemeι
        ∀ a b : k, j.pullbackSectionsLE L.obj ⊤ ⊤ j.preimage_top.ge
          (a • s₀ + b • s₁) = 0 → a = 0 ∧ b = 0 := by
  let Ω := X.relativeDifferentials k
  let : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X Ω :=
    isInvertible_relativeDifferentials (X := X) k
  let U₁ := L.obj.nonvanishingLocus s₀
  obtain ⟨f,hf,hfD⟩ := EPI.NativeLinePencilOrdinaryOpen.actual_native_line_pencil_ordinary_open
    k L s₀ s₁ hs₀ hs
  let O₁ := Ω.nonvanishingLocus ((X.universalDerivation k).d f)
  have hO₁ : O₁ ≠ ⊥ := hfD
  have hOU : O₁ ≤ U₁ := Ω.nonvanishingLocus_le _
  refine ⟨O₁,hO₁,hOU,?_⟩
  intro q hx
  let y : ↥(Spec (.of k)) := IsLocalRing.closedPoint k
  let x := q y
  have hqX : q y = x := rfl
  obtain ⟨W,hW,hxW,hWO₁⟩ := exists_isAffineOpen_mem_and_subset (show x ∈ O₁ from hx)
  let A : X.affineOpens := ⟨W,hW⟩
  have hWU₁ : W ≤ U₁ := hWO₁.trans hOU
  let f' := X.presheaf.map (homOfLE hWU₁).op f
  have hRatio₁ : f' • L.obj.presheaf.map W.leTop.op s₀ =
      L.obj.presheaf.map W.leTop.op s₁ := by
    let t : W ⟶ U₁ := homOfLE hWU₁
    have hPath : (t ≫ U₁.leTop).op = W.leTop.op := Subsingleton.elim _ _
    have hComp (s : Γ(L.obj,⊤)) :
        L.obj.presheaf.map t.op (L.obj.presheaf.map U₁.leTop.op s) =
          L.obj.presheaf.map W.leTop.op s := by
      calc
        _ = L.obj.presheaf.map (t ≫ U₁.leTop).op s := by
          rw [op_comp,Functor.map_comp_apply]
        _ = _ := congrArg (fun i : op (⊤ : X.Opens) ⟶ op W =>
          L.obj.presheaf.map i s) hPath
    calc
      _ = f' • L.obj.presheaf.map t.op (L.obj.presheaf.map U₁.leTop.op s₀) :=
        congrArg (fun z : Γ(L.obj,W) => f' • z) (hComp s₀).symm
      _ = L.obj.presheaf.map t.op (f • L.obj.presheaf.map U₁.leTop.op s₀) :=
        (L.obj.map_smul t f (L.obj.presheaf.map U₁.leTop.op s₀)).symm
      _ = L.obj.presheaf.map t.op (L.obj.presheaf.map U₁.leTop.op s₁) :=
        congrArg (L.obj.presheaf.map t.op) hf
      _ = _ := hComp s₁
  have hD₁ : W ≤ Ω.nonvanishingLocus ((X.universalDerivation k).d f') := by
    have e : (X.universalDerivation k).d f' =
        Ω.presheaf.map (homOfLE hWU₁).op ((X.universalDerivation k).d f) :=
      (X.universalDerivation k).d_map (homOfLE hWU₁).op f
    have hEq : Ω.nonvanishingLocus ((X.universalDerivation k).d f') = W ⊓ O₁ :=
      (congrArg (fun s : Γ(Ω,W) => Ω.nonvanishingLocus s) e).trans
        (Scheme.Modules.nonvanishingLocus_map (M := Ω) (homOfLE hWU₁)
          ((X.universalDerivation k).d f))
    have hEqSet : (Ω.nonvanishingLocus ((X.universalDerivation k).d f') : Set X) =
        (W : Set X) ⊓ (O₁ : Set X) :=
      congrArg (fun U : X.Opens => (U : Set X)) hEq
    have hLe : (W : Set X) ≤ (W : Set X) ⊓ (O₁ : Set X) := le_inf le_rfl hWO₁
    exact hLe.trans_eq hEqSet.symm
  have hOrd (u : Γ(X,W)) (hu : W ≤ Ω.nonvanishingLocus ((X.universalDerivation k).d u)) :
      q.pullbackSections Ω W ((X.universalDerivation k).d u) ≠ 0 := by
    let : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible (Spec (.of k))
      ((Scheme.Modules.pullback q).obj Ω) := inferInstanceAs
        (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible (Spec (.of k))
          ((InvertibleSheaf.pullback q).obj ⟨Ω,inferInstance⟩).obj)
    have hy : y ∈ ((Scheme.Modules.pullback q).obj Ω).nonvanishingLocus
        (q.pullbackSections Ω W ((X.universalDerivation k).d u)) := by
      have heq : ((Scheme.Modules.pullback q).obj Ω).nonvanishingLocus
          (q.pullbackSections Ω W ((X.universalDerivation k).d u)) =
          q ⁻¹ᵁ Ω.nonvanishingLocus ((X.universalDerivation k).d u) :=
        q.nonvanishingLocus_pullbackSections (M := Ω) ((X.universalDerivation k).d u)
      exact (congrArg (fun O : (Spec (.of k)).Opens => y ∈ O) heq).mpr
        (q.mem_preimage.mpr (hqX.symm ▸ hu hxW))
    intro h
    rw [h,Scheme.Modules.nonvanishingLocus_zero] at hy
    exact hy
  exact EPI.NativeLinePencilDoubleJet.actual_native_line_pencil_double_jet_coefficients_zero
      k q A L s₀ s₁ f' hWU₁ hRatio₁ (hOrd f' hD₁)

end
end EPI.NativeLinePencilOrdinaryJetOpen
