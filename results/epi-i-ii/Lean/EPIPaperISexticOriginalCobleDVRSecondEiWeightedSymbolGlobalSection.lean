import EPIPaperISexticOriginalCobleDVRSecondEiWeightedLocalSymbolSection
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-! Glue the actual total extending section's local weighted
symbol as a genuine native Hom section on the whole original
marked E_i. The gluing uses the actual common-chart formula on
cofinal affine refinements of every overlap, with no assumed
compatibility of independently chosen coefficients. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Scheme.Modules
open EPI.ActualOpenDualFrame EPI.ActualNativeAmbientHomCoefficientOverlap
open EPIPaperI.CobleWeightedCartierLift EPIPaperI.CobleWeightedAssociatedGradedIndependence
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev Y := OriginalCobleDVRSecondGlobalRees K v
private abbrev E (i : Fin 10) := OriginalCobleGluedOldUnderlyingExceptionalFibre K (originalCobleFinTenOrder i)
private abbrev A (t : ℕ) := originalCobleDVRSecondExtendingSource K v t
private abbrev B (d q : ℕ) := originalCobleDVRSecondExtendingTarget K v d q
private abbrev C (i : Fin 10) (d q t : ℕ) := OriginalCobleActualEiWeightedFramedChart K v i d q t
private abbrev f (i : Fin 10) := originalCobleActualEiToSecond K v i
private abbrev W (i : Fin 10) (d q t : ℕ) (s : C K v i d q t) : (E K i).Opens := f K v i ⁻¹ᵁ s.chart.A.val
private abbrev H (i : Fin 10) (d q t l k : ℕ) :=
  nativeLinearHomModuleSheaf (originalCobleExtendingWeightedNativeSourceOnEi K v i t)
    (originalCobleExtendingWeightedNativeTargetOnEi K v i d q l k)

theorem original_coble_extending_weighted_symbol_global_section
    (i : Fin 10) (d q t l k : ℕ) (hk : 2*k ≤ l) (m : A K v t ⟶ B K v d q)
    {ι : Type u} (R : ι → C K v i d q t)
    (hCover : (⨆ j, W K v i d q t (R j)) = ⊤)
    (b : ∀ j, ℕ → Γ(Y K v,(R j).chart.A.val))
    (hb : ∀ j, originalCobleActualEiWeightedLocalCoefficient K v i d q t m (R j) -
      homogeneousWeightLift (R j).chart.radius (R j).chart.oldEquation l (b j) ∈
        weightIdeal (R j).chart.radius (R j).chart.oldEquation (l+1)) :
    ∃! s : Γ(H K v i d q t l k,⊤), ∀ j,
      (H K v i d q t l k).presheaf.map (W K v i d q t (R j)).leTop.op s =
        originalCobleActualEiWeightedLocalSymbolSection K v i d q t l k (R j) (b j) := by
  let M := H K v i d q t l k
  let Q (j : ι) : (E K i).Opens := W K v i d q t (R j)
  let u (j : ι) : Γ(M,Q j) := originalCobleActualEiWeightedLocalSymbolSection K v i d q t l k (R j) (b j)
  let G : TopCat.Sheaf AddCommGrpCat (TopCat.of (E K i)) := ⟨M.presheaf,M.isSheaf⟩
  refine G.existsUnique_gluing' Q ⊤ (fun j => (Q j).leTop) hCover.ge u ?_
  intro j₀ j₁
  let V := Q j₀ ⊓ Q j₁
  let g₀ : V ⟶ Q j₀ := homOfLE inf_le_left
  let g₁ : V ⟶ Q j₁ := homOfLE inf_le_right
  let u₀ : Γ(M,V) := M.presheaf.map g₀.op (u j₀)
  let u₁ : Γ(M,V) := M.presheaf.map g₁.op (u j₁)
  change u₀ = u₁
  have hLoc (x : V) : ∃ T : (E K i).Opens, ∃ hTV : T ≤ V, x.val ∈ T ∧
      M.presheaf.map (homOfLE hTV).op u₀ = M.presheaf.map (homOfLE hTV).op u₁ := by
    let s₀ := (R j₀).chart
    let s₁ := (R j₁).chart
    have hx : f K v i x.val ∈ s₀.A.val ⊓ s₁.A.val := x.property
    obtain ⟨r,hr,hxR⟩ := exists_original_coble_actual_Ei_weighted_chart K v i (s₀.A.val ⊓ s₁.A.val) x.val hx
    let T : (E K i).Opens := f K v i ⁻¹ᵁ r.A.val
    have h₀ : r.A.val ≤ s₀.A.val := hr.trans inf_le_left
    have h₁ : r.A.val ≤ s₁.A.val := hr.trans inf_le_right
    let j₀' : T ⟶ Q j₀ := originalCobleActualEiWeightedChartOpenHom K v i r s₀ h₀
    let j₁' : T ⟶ Q j₁ := originalCobleActualEiWeightedChartOpenHom K v i r s₁ h₁
    have hTV : T ≤ V := le_inf j₀'.le j₁'.le
    have hxT : x.val ∈ T := hxR
    let j : T ⟶ V := homOfLE hTV
    have hJ₀ : j ≫ g₀ = j₀' := Subsingleton.elim _ _
    have hJ₁ : j ≫ g₁ = j₁' := Subsingleton.elim _ _
    have hE' : M.presheaf.map j₀'.op (u j₀) = M.presheaf.map j₁'.op (u j₁) :=
      original_coble_actual_Ei_weighted_local_symbols_agree K v i d q t l k hk m
        r (R j₀) (R j₁) h₀ h₁ (b j₀) (b j₁) (hb j₀) (hb j₁)
    refine ⟨T,hTV,hxT,?_⟩
    change M.presheaf.map j.op (M.presheaf.map g₀.op (u j₀)) =
      M.presheaf.map j.op (M.presheaf.map g₁.op (u j₁))
    rw [← ConcreteCategory.comp_apply,← ConcreteCategory.comp_apply,← Functor.map_comp,← Functor.map_comp,
      ← op_comp,← op_comp,hJ₀,hJ₁]
    exact hE'
  choose T hTV hx he using hLoc
  have hLocalCover : V ≤ ⨆ x : V, T x := by
    intro y hy
    exact Opens.mem_iSup.mpr ⟨⟨y,hy⟩,hx ⟨y,hy⟩⟩
  exact G.eq_of_locally_eq' T V (fun x => homOfLE (hTV x)) hLocalCover u₀ u₁ he

end EPIPaperISexticProj.E0AlgebraicSpecialization
