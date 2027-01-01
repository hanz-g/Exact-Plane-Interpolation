import EPINativeProjectedClosedJet
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! The exact rank-nullity computation for the actual fixed native row
and actual closed projected jet. The chosen row's numerical cohomology
inputs are explicit; the connecting obstruction rank is retained. -/
namespace EPI.NativeProjectedClosedJet
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MonoidalCategory
open Scheme.Modules Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry (InvertibleSheaf FiniteLocallyFreeSheaf)
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology cohomologyδBaseLinear exact_sections sections_injective)
open scoped AlgebraicGeometry
universe u

def RankData
    (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    (A V : X.Modules) (M : InvertibleSheaf X) (D : X.IdealSheafData)
    (a : A ⟶ V) (b : V ⟶ M.obj) (w : a ≫ b = 0)
    (hS : (ShortComplex.mk a b w).ShortExact) : Prop :=
    let i : M.obj ⊗ D.sheaf ⟶ M.obj := M.obj ◁ D.sheafι ≫ (ρ_ M.obj).hom
    let obs : Γ(M.obj ⊗ D.sheaf,⊤) →ₗ[k] Cohomology A 1 :=
      (cohomologyδBaseLinear k X hS 0 1 rfl).comp
        ((cohomologyMapBaseLinear k X i 0).comp
          (cohomologyZeroBaseLinearEquiv k X (M.obj ⊗ D.sheaf)).symm.toLinearMap)
    let jet (x : Γ(V,⊤)) :=
      ((Scheme.Modules.pullback D.subschemeι).map b).app ⊤
        (D.subschemeι.pullbackSectionsLE V ⊤ ⊤ D.subschemeι.preimage_top.ge x)
    ∃ B₀ : Submodule k Γ(V,⊤),
      Module.Finite k Γ(V,⊤) ∧ Module.Finite k B₀ ∧
      (∀ x : Γ(V,⊤), x ∈ B₀ ↔ jet x = 0) ∧
      Module.finrank k B₀ + Module.finrank k obs.range = 6 ∧
      Module.finrank k obs.range ≤ 2 ∧ 4 ≤ Module.finrank k B₀ ∧ Module.finrank k B₀ ≤ 6

theorem actual_native_projected_closed_jet_rank
    (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    (A V : X.Modules) (M : InvertibleSheaf X) (D : X.IdealSheafData)
    (a : A ⟶ V) (b : V ⟶ M.obj) (w : a ≫ b = 0)
    (hS : (ShortComplex.mk a b w).ShortExact)
    (hData : Data k A V M D a b w hS)
    (hUnit₀ : Module.finrank k Γ(A,⊤) = 1)
    (hUnit₁ : Module.finrank k (Cohomology A 1) = 2)
    (hM₀ : Module.finrank k Γ(M.obj,⊤) = 8)
    (hTw₀ : Module.finrank k Γ(M.obj ⊗ D.sheaf,⊤) = 5) :
    RankData k A V M D a b w hS := by
  let i : M.obj ⊗ D.sheaf ⟶ M.obj := M.obj ◁ D.sheafι ≫ (ρ_ M.obj).hom
  let obs : Γ(M.obj ⊗ D.sheaf,⊤) →ₗ[k] Cohomology A 1 :=
    (cohomologyδBaseLinear k X hS 0 1 rfl).comp
      ((cohomologyMapBaseLinear k X i 0).comp
        (cohomologyZeroBaseLinearEquiv k X (M.obj ⊗ D.sheaf)).symm.toLinearMap)
  let jet (x : Γ(V,⊤)) := ((Scheme.Modules.pullback D.subschemeι).map b).app ⊤
    (D.subschemeι.pullbackSectionsLE V ⊤ ⊤ D.subschemeι.preimage_top.ge x)
  have hData' :
      (∀ x : Γ(V,⊤), jet x = 0 ↔
        ∃! y : Γ(M.obj ⊗ D.sheaf,⊤), i.app ⊤ y = b.app ⊤ x) ∧
      (∀ y : Γ(M.obj ⊗ D.sheaf,⊤), obs y = 0 ↔
        ∃ x : Γ(V,⊤), jet x = 0 ∧ b.app ⊤ x = i.app ⊤ y) := hData
  obtain ⟨hProject,hObs⟩ := hData'
  let : Module.Finite k Γ(A,⊤) :=
    Module.finite_of_finrank_pos (by rw [hUnit₀]; decide)
  let : Module.Finite k (Cohomology (A) 1) :=
    Module.finite_of_finrank_pos (by rw [hUnit₁]; decide)
  let : Module.Finite k Γ(M.obj,⊤) := Module.finite_of_finrank_pos (by rw [hM₀]; decide)
  let : Module.Finite k Γ(M.obj ⊗ D.sheaf,⊤) :=
    Module.finite_of_finrank_pos (by rw [hTw₀]; decide)
  let mapΓ {U W : X.Modules} (l : U ⟶ W) : Γ(U,⊤) →ₗ[k] Γ(W,⊤) :=
    (cohomologyZeroBaseLinearEquiv k X W).toLinearMap.comp
      ((cohomologyMapBaseLinear k X l 0).comp
        (cohomologyZeroBaseLinearEquiv k X U).symm.toLinearMap)
  have mapRead {U W : X.Modules} (l : U ⟶ W) (x : Γ(U,⊤)) :
      mapΓ l x = l.app ⊤ x := by
    change cohomologyZeroBaseLinearEquiv k X W
      (cohomologyMapBaseLinear k X l 0
        ((cohomologyZeroBaseLinearEquiv k X U).symm x)) = _
    rw [cohomologyZeroBaseLinearEquiv_naturality,LinearEquiv.apply_symm_apply]
  let aΓ : Γ(A,⊤) →ₗ[k] Γ(V,⊤) := mapΓ a
  let bΓ : Γ(V,⊤) →ₗ[k] Γ(M.obj,⊤) := mapΓ b
  let iΓ : Γ(M.obj ⊗ D.sheaf,⊤) →ₗ[k] Γ(M.obj,⊤) := mapΓ i
  let : Mono a := hS.mono_f
  have hAInj : Function.Injective aΓ := by
    intro x y h
    exact (sections_injective a) ((mapRead a x).symm.trans (h.trans (mapRead a y)))
  let E : FiniteLocallyFreeSheaf X := (InvertibleSheaf.toFiniteLocallyFree X).obj M
  let B : M.obj ⊗ D.sheaf ⟶ M.obj ⊗ (𝟙_ X.Modules) := M.obj ◁ D.sheafι
  let : Mono B := (D.shortExact_tensor_toPushforwardSubscheme E.obj).mono_f
  let : Mono i := inferInstanceAs (Mono (B ≫ (ρ_ M.obj).hom))
  have hIApp : Function.Injective (i.app ⊤) := sections_injective i
  have hIInj : Function.Injective iΓ := by
    intro x y h
    exact hIApp ((mapRead i x).symm.trans (h.trans (mapRead i y)))
  have hExact : Function.Exact ⇑aΓ ⇑bΓ := by
    intro x
    constructor
    · intro hx
      obtain ⟨u,hu⟩ := (exact_sections hS x).mp ((mapRead b x).symm.trans hx)
      exact ⟨u,(mapRead a u).trans hu⟩
    · rintro ⟨u,hu⟩
      exact (mapRead b x).trans ((exact_sections hS x).mpr ⟨u,(mapRead a u).symm.trans hu⟩)
  let : Module.Finite k Γ(V,⊤) := hExact.moduleFinite
  let B₀ : Submodule k Γ(V,⊤) := iΓ.range.comap bΓ
  have hB₀ (x : Γ(V,⊤)) : x ∈ B₀ ↔ jet x = 0 := by
    constructor
    · intro hx
      change bΓ x ∈ iΓ.range at hx
      obtain ⟨y,hy⟩ := LinearMap.mem_range.mp hx
      have e : i.app ⊤ y = b.app ⊤ x :=
        (mapRead i y).symm.trans (hy.trans (mapRead b x))
      exact (hProject x).mpr ⟨y,e,fun z hz => hIApp (hz.trans e.symm)⟩
    · intro hx
      obtain ⟨y,hy,_⟩ := (hProject x).mp hx
      change bΓ x ∈ iΓ.range
      exact ⟨y,(mapRead i y).trans (hy.trans (mapRead b x).symm)⟩
  have hInf : bΓ.range ⊓ iΓ.range = obs.ker.map iΓ := by
    ext z
    change (z ∈ bΓ.range ∧ z ∈ iΓ.range) ↔ z ∈ obs.ker.map iΓ
    constructor
    · rintro ⟨hb,hi⟩
      obtain ⟨x,hx⟩ := LinearMap.mem_range.mp hb
      obtain ⟨y,hy⟩ := LinearMap.mem_range.mp hi
      have hxB : x ∈ B₀ := by
        change bΓ x ∈ iΓ.range
        rw [hx]
        exact hi
      have hyx : b.app ⊤ x = i.app ⊤ y :=
        (mapRead b x).symm.trans (hx.trans (hy.symm.trans (mapRead i y)))
      have ho : obs y = 0 := (hObs y).mpr ⟨x,(hB₀ x).mp hxB,hyx⟩
      exact ⟨y,LinearMap.mem_ker.mpr ho,hy⟩
    · intro hz
      obtain ⟨y,hy,hz'⟩ := Submodule.mem_map.mp hz
      obtain ⟨x,_,hbx⟩ := (hObs y).mp (LinearMap.mem_ker.mp hy)
      exact ⟨⟨x,(mapRead b x).trans (hbx.trans ((mapRead i y).symm.trans hz'))⟩,⟨y,hz'⟩⟩
  have hRng : (bΓ.domRestrict B₀).range = bΓ.range ⊓ iΓ.range := by
    ext x
    constructor
    · intro hx
      obtain ⟨y,hy⟩ := LinearMap.mem_range.mp hx
      have hy' : bΓ (y : Γ(V,⊤)) = x := hy
      have hh : bΓ (y : Γ(V,⊤)) ∈ iΓ.range := y.property
      rw [hy'] at hh
      exact ⟨⟨y.val,hy'⟩,hh⟩
    · rintro ⟨hx,hz⟩
      obtain ⟨y,hy⟩ := LinearMap.mem_range.mp hx
      have hyB : y ∈ B₀ := by
        change bΓ y ∈ iΓ.range
        rw [hy]
        exact hz
      exact ⟨⟨y,hyB⟩,hy⟩
  have hKerLe : bΓ.ker ≤ B₀ := by
    intro x hx
    change bΓ x ∈ iΓ.range
    rw [LinearMap.mem_ker.mp hx]
    exact Submodule.zero_mem _
  have hKer₁ : Module.finrank k bΓ.ker = 1 := by
    rw [LinearMap.exact_iff.mp hExact,LinearMap.finrank_range_of_inj hAInj,hUnit₀]
  have hBKer : Module.finrank k (bΓ.domRestrict B₀).ker = 1 := by
    rw [LinearMap.ker_domRestrict]
    exact (Submodule.comapSubtypeEquivOfLe hKerLe).finrank_eq.trans hKer₁
  have hBRng : Module.finrank k (bΓ.domRestrict B₀).range = Module.finrank k obs.ker := by
    rw [hRng,hInf]
    exact (Submodule.equivMapOfInjective iΓ hIInj obs.ker).finrank_eq.symm
  have hBdim := (bΓ.domRestrict B₀).finrank_range_add_finrank_ker
  rw [hBRng,hBKer] at hBdim
  have hObsDim := obs.finrank_range_add_finrank_ker
  rw [hTw₀] at hObsDim
  have hObsLe := obs.range.finrank_le
  rw [hUnit₁] at hObsLe
  have hDimSum : Module.finrank k B₀ + Module.finrank k obs.range = 6 := by omega
  have hLow : 4 ≤ Module.finrank k B₀ := by omega
  have hHigh : Module.finrank k B₀ ≤ 6 := by omega
  exact ⟨B₀,inferInstance,inferInstance,hB₀,hDimSum,hObsLe,hLow,hHigh⟩

end
end EPI.NativeProjectedClosedJet
