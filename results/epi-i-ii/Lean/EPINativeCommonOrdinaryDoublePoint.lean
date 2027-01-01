import EPINativeLinePencilOrdinaryOpen
import EPINativeLinePencilDoubleJet
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
/-! Choose an actual common ordinary rational double point, distinct
from both supplied points P and Q₀, for two actual independent line
pencils on a smooth proper characteristic-zero curve. -/
namespace EPI.NativeCommonOrdinaryDoublePoint
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open Scheme.Modules Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry
universe u

theorem actual_native_common_ordinary_double_point
    (k : Type u) [Field k] [CharZero k] [IsAlgClosed k]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsIntegral X]
    [IsProper (X ↘ Spec (.of k))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]
    [GeometricallyConnected (X ↘ Spec (.of k))]
    (p q₀ : Spec (.of k) ⟶ X)
    (hp : p ≫ (X ↘ Spec (.of k)) = 𝟙 _)
    (hq₀ : q₀ ≫ (X ↘ Spec (.of k)) = 𝟙 _)
    (L N : InvertibleSheaf X)
    (s₀ s₁ : Γ(L.obj,⊤)) (t₀ t₁ : Γ(N.obj,⊤))
    (hs₀ : s₀ ≠ 0) (hs : ∀ c : k, s₁ ≠ c • s₀)
    (ht₀ : t₀ ≠ 0) (ht : ∀ c : k, t₁ ≠ c • t₀) :
    ∃ q : Spec (.of k) ⟶ X, q ≫ (X ↘ Spec (.of k)) = 𝟙 _ ∧
      q (IsLocalRing.closedPoint k) ≠ p (IsLocalRing.closedPoint k) ∧
      q (IsLocalRing.closedPoint k) ≠ q₀ (IsLocalRing.closedPoint k) ∧
      let j := (q.ker^2).subschemeι
      (∀ a b : k, j.pullbackSectionsLE L.obj ⊤ ⊤ j.preimage_top.ge
        (a • s₀ + b • s₁) = 0 → a = 0 ∧ b = 0) ∧
      (∀ a b : k, j.pullbackSectionsLE N.obj ⊤ ⊤ j.preimage_top.ge
        (a • t₀ + b • t₁) = 0 → a = 0 ∧ b = 0) := by
  let Ω := X.relativeDifferentials k
  let : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X Ω :=
    isInvertible_relativeDifferentials (X := X) k
  let U₁ := L.obj.nonvanishingLocus s₀
  let U₂ := N.obj.nonvanishingLocus t₀
  obtain ⟨f,hf,hfD⟩ := EPI.NativeLinePencilOrdinaryOpen.actual_native_line_pencil_ordinary_open
    k L s₀ s₁ hs₀ hs
  obtain ⟨g,hg,hgD⟩ := EPI.NativeLinePencilOrdinaryOpen.actual_native_line_pencil_ordinary_open
    k N t₀ t₁ ht₀ ht
  let O₁ := Ω.nonvanishingLocus ((X.universalDerivation k).d f)
  let O₂ := Ω.nonvanishingLocus ((X.universalDerivation k).d g)
  have hO₁ : O₁ ≠ ⊥ := hfD
  have hO₂ : O₂ ≠ ⊥ := hgD
  have hmem (O : X.Opens) (hO : O ≠ ⊥) : genericPoint X ∈ O := by
    obtain ⟨y,hy⟩ := (TopologicalSpace.Opens.ne_bot_iff_nonempty O).mp hO
    let : Nonempty O := ⟨⟨y,hy⟩⟩
    exact Scheme.genericPoint_mem O
  let : X.IsCurveOver k := Scheme.IsCurveOver.of_smooth k X
  have hDim := Scheme.IsCurveOver.topologicalKrullDim_eq_one (X := X) k
  let z := p (IsLocalRing.closedPoint k)
  let z₀ := q₀ (IsLocalRing.closedPoint k)
  have hc₁ : IsClosed ({z} : Set X) := TauCeti.AlgebraicGeometry.isClosed_singleton_of_section hp
  have hc₂ : IsClosed ({z₀} : Set X) := TauCeti.AlgebraicGeometry.isClosed_singleton_of_section hq₀
  have hn₁ : z ≠ genericPoint X :=
    (TauCeti.AlgebraicGeometry.Scheme.coheight_eq_one_iff_ne_genericPoint hDim.le).mp
      (Scheme.IsCurveOver.coheight_section_eq_one k hp)
  have hn₂ : z₀ ≠ genericPoint X :=
    (TauCeti.AlgebraicGeometry.Scheme.coheight_eq_one_iff_ne_genericPoint hDim.le).mp
      (Scheme.IsCurveOver.coheight_section_eq_one k hq₀)
  let W₀ : X.Opens := ⟨({z} ∪ {z₀})ᶜ,(hc₁.union hc₂).isOpen_compl⟩
  let O := (O₁ ⊓ O₂) ⊓ W₀
  have hη : genericPoint X ∈ O :=
    ⟨⟨hmem O₁ hO₁,hmem O₂ hO₂⟩,by
      change genericPoint X ∉ ({z} ∪ {z₀} : Set X)
      simp only [Set.mem_union,Set.mem_singleton_iff,not_or]
      exact ⟨Ne.symm hn₁,Ne.symm hn₂⟩⟩
  let rr := X ↘ Spec (.of k)
  let : Smooth rr := SmoothOfRelativeDimension.smooth 1 rr
  let : LocallyOfFiniteType rr := inferInstance
  let : JacobsonSpace ↥X := LocallyOfFiniteType.jacobsonSpace rr
  obtain ⟨x,hx,hxc⟩ := nonempty_inter_closedPoints (Z := (O : Set X))
    ⟨genericPoint X,hη⟩ O.isOpen.isLocallyClosed
  have hxClosed : IsClosed ({x} : Set X) := hxc
  let q := pointOfClosedPoint rr x hxClosed
  have hq : q ≫ rr = 𝟙 _ := pointOfClosedPoint_comp rr x hxClosed
  let y : ↥(Spec (.of k)) := IsLocalRing.closedPoint k
  have hqX : q y = x := pointOfClosedPoint_apply rr x hxClosed y
  have hne : x ≠ z ∧ x ≠ z₀ := by
    have hxW : x ∈ W₀ := hx.2
    change x ∉ ({z} ∪ {z₀} : Set X) at hxW
    simpa only [Set.mem_union,Set.mem_singleton_iff,not_or] using hxW
  obtain ⟨W,hW,hxW,hWO⟩ := exists_isAffineOpen_mem_and_subset (show x ∈ O from hx)
  let A : X.affineOpens := ⟨W,hW⟩
  have hWO₁ : W ≤ O₁ := hWO.trans (inf_le_left.trans inf_le_left)
  have hWO₂ : W ≤ O₂ := hWO.trans (inf_le_left.trans inf_le_right)
  have hWU₁ : W ≤ U₁ := hWO₁.trans (Ω.nonvanishingLocus_le _)
  have hWU₂ : W ≤ U₂ := hWO₂.trans (Ω.nonvanishingLocus_le _)
  let f' := X.presheaf.map (homOfLE hWU₁).op f
  let g' := X.presheaf.map (homOfLE hWU₂).op g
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
  have hRatio₂ : g' • N.obj.presheaf.map W.leTop.op t₀ =
      N.obj.presheaf.map W.leTop.op t₁ := by
    let t : W ⟶ U₂ := homOfLE hWU₂
    have hPath : (t ≫ U₂.leTop).op = W.leTop.op := Subsingleton.elim _ _
    have hComp (s : Γ(N.obj,⊤)) :
        N.obj.presheaf.map t.op (N.obj.presheaf.map U₂.leTop.op s) =
          N.obj.presheaf.map W.leTop.op s := by
      calc
        _ = N.obj.presheaf.map (t ≫ U₂.leTop).op s := by
          rw [op_comp,Functor.map_comp_apply]
        _ = _ := congrArg (fun i : op (⊤ : X.Opens) ⟶ op W =>
          N.obj.presheaf.map i s) hPath
    calc
      _ = g' • N.obj.presheaf.map t.op (N.obj.presheaf.map U₂.leTop.op t₀) :=
        congrArg (fun z : Γ(N.obj,W) => g' • z) (hComp t₀).symm
      _ = N.obj.presheaf.map t.op (g • N.obj.presheaf.map U₂.leTop.op t₀) :=
        (N.obj.map_smul t g (N.obj.presheaf.map U₂.leTop.op t₀)).symm
      _ = N.obj.presheaf.map t.op (N.obj.presheaf.map U₂.leTop.op t₁) :=
        congrArg (N.obj.presheaf.map t.op) hg
      _ = _ := hComp t₁
  have hD₁ : W ≤ Ω.nonvanishingLocus ((X.universalDerivation k).d f') := by
    have e : (X.universalDerivation k).d f' =
        Ω.presheaf.map (homOfLE hWU₁).op ((X.universalDerivation k).d f) :=
      (X.universalDerivation k).d_map (homOfLE hWU₁).op f
    have hEq : Ω.nonvanishingLocus ((X.universalDerivation k).d f') = W ⊓ O₁ :=
      (congrArg (fun s : Γ(Ω,W) => Ω.nonvanishingLocus s) e).trans
        (Scheme.Modules.nonvanishingLocus_map (M := Ω) (homOfLE hWU₁)
          ((X.universalDerivation k).d f))
    exact (le_inf le_rfl hWO₁).trans_eq hEq.symm
  have hD₂ : W ≤ Ω.nonvanishingLocus ((X.universalDerivation k).d g') := by
    have e : (X.universalDerivation k).d g' =
        Ω.presheaf.map (homOfLE hWU₂).op ((X.universalDerivation k).d g) :=
      (X.universalDerivation k).d_map (homOfLE hWU₂).op g
    have hEq : Ω.nonvanishingLocus ((X.universalDerivation k).d g') = W ⊓ O₂ :=
      (congrArg (fun s : Γ(Ω,W) => Ω.nonvanishingLocus s) e).trans
        (Scheme.Modules.nonvanishingLocus_map (M := Ω) (homOfLE hWU₂)
          ((X.universalDerivation k).d g))
    exact (le_inf le_rfl hWO₂).trans_eq hEq.symm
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
  refine ⟨q,hq,fun e => hne.1 (hqX.symm.trans e),
    fun e => hne.2 (hqX.symm.trans e),?_⟩
  exact ⟨EPI.NativeLinePencilDoubleJet.actual_native_line_pencil_double_jet_coefficients_zero
      k q A L s₀ s₁ f' hWU₁ hRatio₁ (hOrd f' hD₁),
    EPI.NativeLinePencilDoubleJet.actual_native_line_pencil_double_jet_coefficients_zero
      k q A N t₀ t₁ g' hWU₂ hRatio₂ (hOrd g' hD₂)⟩

end
end EPI.NativeCommonOrdinaryDoublePoint
