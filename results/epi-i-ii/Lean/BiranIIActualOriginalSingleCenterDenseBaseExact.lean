import BiranIIJointOriginalSurfaceInterpolation
import BiranIIActualNativeInvertibleIdealSectionsAntitone
import BiranIIActualFullInnerRosterSingleCenterMaximum
import EPIThickeningCentralDivisor

/-! The literal one-center consequence of the genuine original joint
interpolation geometry: on the actual marked Cartesian surface,
the specified native weighted ideal-line has exact global sections
on a dense ordered configuration open. The rank inputs are the
actual inner affine jet kernel/cokernel and the actual outer
ideal-tensor dimensions, not a generic model or a chosen chart.
The printed cohomological hypotheses will be read back into these
native rank inputs in the terminal Theorem A. -/
namespace BiranII.JointOrdinary
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open BiranII.JointGluing
open BiranII.NativeOrderedSchemePower BiranII.NativeOrderedDistinctConfiguration
open BiranII.NativeOrderedCartesianMarkedSections
open EPI.ActualOpenDualFrame EPI.ActualSiteTensorSection
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
set_option maxRecDepth 4096
noncomputable section
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

theorem actual_original_single_center_dense_base_exact
    {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
    {Y : Scheme.{u}} [IsIntegral Y]
    (π : Y ⟶ Spec (.of k)) [SmoothOfRelativeDimension 2 π] [IsProper π]
    (p : Spec (.of k) ⟶ Y) (hp : p ≫ π = 𝟙 (Spec (.of k)))
    (D₀ : InvertibleSheaf Y) (h₂ : Subsingleton (Cohomology D₀.obj 2))
    (hFinite : let _ : Y.Over (Spec (.of k)) := ⟨π⟩; Module.Finite k Γ(D₀.obj,⊤))
    {ι : Type u} [Fintype ι] (q : ι → k × k) (hq : Function.Injective q)
    (n : ι → ℕ) (r : ℕ) (hc : critical (jetLength n) r)
    (hInnerKer : planeDim n q r = 0) (hInnerCok : Subsingleton (bubbleCokernel n q r)) :
    let C : Type u := ULift.{u} Unit
    let _ : Y.Over (Spec (.of k)) := ⟨π⟩
    let χ : ℤ := (Module.finrank k (Cohomology D₀.obj 0) : ℤ) -
      (Module.finrank k (Cohomology D₀.obj 1) : ℤ)
    let out (j : ℕ) : ℤ := Module.finrank k Γ(siteTensor D₀.obj (p.ker^j).sheaf,⊤)
    out r = max (χ-tri r) 0 →
    (tri r < jetLength n → out (r+1) = max (χ-tri (r+1)) 0) →
    let s : Finset (Σ _ : C, ι) := Finset.univ
    let w (b : s) := n b.val.2
    let N := Fintype.card s
    ∃ e : s ≃ ι, (∀ b, e b = b.val.2) ∧ N = Fintype.card ι ∧
      ∃ G : (orderedPower π N).Opens,
        Dense (G : Set (orderedPower π N)) ∧
        Dense ((orderedDistinctOpen π N).ι ⁻¹' (G : Set (orderedPower π N))) ∧
        (∃ t₀ : Spec (.of (FractionRing (PowerSeries k))) ⟶ orderedPower π N,
          t₀ ≫ orderedGround π N =
            Spec.map (CommRingCat.ofHom (algebraMap k (FractionRing (PowerSeries k)))) ∧
          ∀ x : Spec (.of (FractionRing (PowerSeries k))), t₀ x ∈ G ∧ t₀ x ∈ orderedDistinctOpen π N) ∧
        ∀ (F : Type u) [Field F] [Algebra k F] {Y₁ : Scheme.{u}} [Y₁.Over (Spec (.of F))]
          (g : Y₁ ⟶ Y) (H : IsPullback g (Y₁ ↘ Spec (.of F)) π
            (Spec.map (CommRingCat.ofHom (algebraMap k F))))
          (t : Spec (.of F) ⟶ orderedPower π N)
          (ht : t ≫ orderedGround π N = Spec.map (CommRingCat.ofHom (algebraMap k F)))
          (x : Spec (.of F)), t x ∈ G → t x ∈ orderedDistinctOpen π N →
          let m (a : s) : Spec (.of F) ⟶ Y₁ :=
            configurationMark (k := k) (F := F) (X := Y) (Y := Y₁) (I := s) g H t ht a
          let Q := (Scheme.Modules.pullback g).obj D₀.obj
          let K : Y₁.IdealSheafData := ∏ a : s, (m a).ker ^ w a
          let L := siteTensor Q K.sheaf
          Module.Finite F Γ(L,⊤) ∧
            (Module.finrank F Γ(L,⊤) : ℤ) = max (χ - (jetLength n : ℤ)) 0 := by
  classical
  intro C ovY χ out hOuter hOuter' s w N
  let _ : Y.Over (Spec (.of k)) := ovY
  let m₀ : C → (Spec (.of k) ⟶ Y) := fun _ => p
  have hDistinct : Function.Injective (fun i : C => m₀ i (⊥ : PrimeSpectrum k)) :=
    fun i j _ => Subsingleton.elim i j
  let _ : Module.Finite k Γ(D₀.obj,⊤) := hFinite
  have hD := EPI.ExtRow.Thickening.frames_line D₀
  let P₀ : ∀ _ : C, ι → k × k := fun _ => q
  let nH : (Σ _ : C, ι) → ℕ := fun a => n a.2
  let nV : C → ℕ := fun _ => r
  let FOwn (i : C) : Finset ι :=
    (@Finset.univ ι (Fintype.ofFinite ι)).filter (fun a => (⟨i,a⟩ : Σ _ : C,ι) ∈ s)
  let HH (T : Finset C) : ℤ :=
    let S : Y.IdealSheafData := ∏ b ∈ (Finset.univ : Finset C), (m₀ b).ker ^
      (nV b + if b ∈ T then 1 else 0)
    (Module.finrank k Γ(siteTensor D₀.obj S.sheaf,⊤) : ℤ)
  let kerD (i : C) : ℕ := Module.finrank k (LinearMap.ker
    (atSites (fun a : FOwn i => n a.val) (fun a : FOwn i => q a.val) r))
  let cokD (i : C) : ℕ := Module.finrank k (Targets k (fun a : FOwn i => n a.val) ⧸
    LinearMap.range (atSites (fun a : FOwn i => n a.val) (fun a : FOwn i => q a.val) (r+1)))
  let aa (i : C) : ℤ := (jetLength (fun a : FOwn i => n a.val) : ℤ)-tri r
  have hOwn (i : C) (a : ι) : a ∈ FOwn i :=
    Finset.mem_filter.mpr ⟨@Finset.mem_univ ι (Fintype.ofFinite ι) a,Finset.mem_univ _⟩
  have hDfs (i : C) := actual_full_inner_selected_roster_zero_defects
    (FOwn i) (hOwn i) n q r hInnerKer hInnerCok
  have hKer (i : C) : (kerD i : ℤ) = 0 := by exact_mod_cast (hDfs i).1
  have hCok (i : C) : (cokD i : ℤ) = 0 := by exact_mod_cast (hDfs i).2.1
  have hAA (i : C) : aa i = (jetLength n : ℤ)-tri r := by
    change (jetLength (fun a : FOwn i => n a.val) : ℤ)-tri r =
      (jetLength n : ℤ)-tri r
    rw [(hDfs i).2.2]
  have hHE : HH ∅ = out r := by
    have hP : (∏ b ∈ (Finset.univ : Finset C), (m₀ b).ker ^
        (nV b + if b ∈ (∅ : Finset C) then 1 else 0)) = p.ker^r := by
      simp [m₀,nV]
    exact congrArg (fun S : Y.IdealSheafData =>
      (Module.finrank k Γ(siteTensor D₀.obj S.sheaf,⊤) : ℤ)) hP
  have hHF : HH Finset.univ = out (r+1) := by
    have hP : (∏ b ∈ (Finset.univ : Finset C), (m₀ b).ker ^
        (nV b + if b ∈ (Finset.univ : Finset C) then 1 else 0)) = p.ker^(r+1) := by
      simp [m₀,nV]
    exact congrArg (fun S : Y.IdealSheafData =>
      (Module.finrank k Γ(siteTensor D₀.obj S.sheaf,⊤) : ℤ)) hP
  have hLe : p.ker^(r+1) ≤ p.ker^r := by
    rw [pow_succ]
    exact mul_le_of_le_one_right bot_le le_top
  have hMon : HH Finset.univ ≤ HH ∅ := by
    rw [hHF,hHE]
    change (Module.finrank k Γ(siteTensor D₀.obj (p.ker^(r+1)).sheaf,⊤) : ℤ) ≤
      (Module.finrank k Γ(siteTensor D₀.obj (p.ker^r).sheaf,⊤) : ℤ)
    exact_mod_cast (actual_native_invertible_ideal_sections_antitone D₀ _ _ hLe).2.2
  have hGl := original_surface_interpolation (ι := C) (Marks := fun _ => ι) π m₀
    (fun _ => hp) hDistinct P₀ (fun _ => hq) s nH nV D₀.obj hD inferInstance
  obtain ⟨u,_,hMax,G,hG,hGD,ht₀,hAll⟩ := hGl
  let bnd := u + ∑ i : C, (kerD i : ℤ)
  have hMax' : maximumAt (defects HH aa (fun i => (kerD i : ℤ)) (fun i => (cokD i : ℤ))) bnd := hMax
  have hbnd : bnd ≤ max (χ - (jetLength n : ℤ)) 0 :=
    actual_original_single_center_defect_maximum_upper HH aa (fun i => (kerD i : ℤ)) (fun i => (cokD i : ℤ))
      r (jetLength n) χ bnd hc hAA hKer hCok (hHE.trans hOuter) hMon
      (fun h => hHF.trans (hOuter' h)) hMax'
  let e : s ≃ ι :=
    { toFun := fun a => a.val.2
      invFun := fun i => ⟨⟨default,i⟩,Finset.mem_univ _⟩
      left_inv := by
        rintro ⟨⟨c,i⟩,hi⟩
        apply Subtype.ext
        have h : (default : C) = c := Subsingleton.elim _ _
        cases h
        rfl
      right_inv := fun _ => rfl }
  have hLen : jetLength w = jetLength n := by
    unfold jetLength
    exact Fintype.sum_equiv e _ _ (fun _ => rfl)
  refine ⟨e,fun _ => rfl,Fintype.card_congr e,G,hG,hGD,ht₀,?_⟩
  intro F instField instAlg Y₁ ovY₁ g H t ht x hGx hd m Q K L
  let _ : Y₁.Over (Spec (.of F)) := ovY₁
  have hBase := hAll F g H t ht x hGx hd
  have hUpper : (Module.finrank F Γ(L,⊤) : ℤ) ≤ bnd := hBase.2.1
  let _ : Subsingleton (Cohomology D₀.obj 2) := h₂
  have h₂Z : Module.finrank k (Cohomology D₀.obj 2) = 0 := Module.finrank_zero_of_subsingleton
  have hLower : max ((Module.finrank k (Cohomology D₀.obj 0) : ℤ) -
      (Module.finrank k (Cohomology D₀.obj 1) : ℤ) +
      (Module.finrank k (Cohomology D₀.obj 2) : ℤ) - (jetLength w : ℤ)) 0 ≤
        (Module.finrank F Γ(L,⊤) : ℤ) := hBase.2.2.2 h₂
  rw [h₂Z,Nat.cast_zero,add_zero,hLen] at hLower
  change max (χ - (jetLength n : ℤ)) 0 ≤ (Module.finrank F Γ(L,⊤) : ℤ) at hLower
  exact ⟨hBase.1,by omega⟩

end
end BiranII.JointOrdinary
