import BiranIINativeOfficialOrdinaryMarkedSignedKernel

/-! Original finite marked blowups with zero-weight omitted points: the
two physical surfaces (both actual ideal-sheaf blowups) have their
weighted global section spaces identified with one and the same native
base ideal-line sections. This is the retained-point operation in
Paper II §10.1; no replacement of the geometric marks is made. -/
namespace BiranII.NativeOfficialMarkedRetainedLineComparison
open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.LineBundleClass
open EPI.ActualOpenDualFrame EPI.ActualSiteTensorSection
open BiranII.NativeCofinalLineOfficialInvertible
open BiranII.NativeOfficialOrdinaryMarkedSignedKernel
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u w z
variable {k : Type u} [Field k] {Y : Scheme.{u}}

theorem actual_native_official_marked_retained_line_comparison
    (π : Y ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 2 π] [IsSeparated π]
    {ι : Type w} [Fintype ι] (m : ι → (Spec (CommRingCat.of k) ⟶ Y))
    (hbase : ∀ i, m i ≫ π = 𝟙 (Spec (CommRingCat.of k)))
    (distinct : Function.Injective (fun i => m i (⊥ : PrimeSpectrum k)))
    (Q : Y.Modules) (hQ : HasNativeCofinalFrames Q)
    (n : ι → ℤ) (hn : ∀ i, -1 ≤ n i)
    {R : Type z} [Fintype R] (r : R → ι) (hr : Function.Injective r)
    (hZero : ∀ i, i ∉ Set.range r → (n i).toNat = 0) :
    let mR (i : R) := m (r i)
    let I : Y.IdealSheafData := ⨅ i, (m i).ker
    let J : Y.IdealSheafData := ⨅ i, (mR i).ker
    let X := I.blowup
    let Z := J.blowup
    let β := I.blowupToBase
    let γ := J.blowupToBase
    let K : Y.IdealSheafData := ∏ i, (m i).ker ^ (n i).toNat
    let QB : InvertibleSheaf Y := ⟨Q,actual_native_cofinal_line_isInvertible Q hQ⟩
    let _ : Y.Over (Spec (CommRingCat.of k)) := ⟨π⟩
    let _ : X.Over (Spec (CommRingCat.of k)) := ⟨β ≫ π⟩
    let _ : Z.Over (Spec (CommRingCat.of k)) := ⟨γ ≫ π⟩
    ∃ (hCart : ∀ i, ((m i).ker.comap β).IsEffectiveCartier)
      (hCartR : ∀ i, ((mR i).ker.comap γ).IsEffectiveCartier),
      let C := LineBundleClass.pullback β (mk QB) * (∏ i, mk (hCart i).toInvertibleSheaf ^ n i)
      let CR := LineBundleClass.pullback γ (mk QB) *
        (∏ i : R, mk (hCartR i).toInvertibleSheaf ^ n (r i))
      (∃ M : InvertibleSheaf X, mk M = C ∧ HasNativeCofinalFrames M.obj) ∧
      (∃ M : InvertibleSheaf Z, mk M = CR ∧ HasNativeCofinalFrames M.obj) ∧
      (∀ M : InvertibleSheaf X, mk M = C →
        Nonempty (Γ(M.obj,⊤) ≃ₗ[k] Γ(siteTensor Q K.sheaf,⊤))) ∧
      (∀ N : InvertibleSheaf Z, mk N = CR →
        Nonempty (Γ(N.obj,⊤) ≃ₗ[k] Γ(siteTensor Q K.sheaf,⊤))) := by
  classical
  intro mR I J X Z β γ K QB ovY ovX ovZ
  let _ : Y.Over (Spec (CommRingCat.of k)) := ovY
  let _ : X.Over (Spec (CommRingCat.of k)) := ovX
  let _ : Z.Over (Spec (CommRingCat.of k)) := ovZ
  have hbaseR (i : R) : mR i ≫ π = 𝟙 (Spec (CommRingCat.of k)) := hbase (r i)
  have distR : Function.Injective (fun i : R => mR i (⊥ : PrimeSpectrum k)) := by
    intro i j h
    exact hr (distinct h)
  obtain ⟨hCart,hRep,hKernel⟩ :=
    actual_native_official_ordinary_marked_signed_kernel π m hbase distinct Q hQ n hn
  obtain ⟨hCartR,hRepR,hKernelR⟩ :=
    actual_native_official_ordinary_marked_signed_kernel π mR hbaseR distR Q hQ
      (fun i : R => n (r i)) (fun i => hn (r i))
  let KR : Y.IdealSheafData := ∏ i : R, (mR i).ker ^ (n (r i)).toNat
  have hKR : KR = K := by
    let f (i : ι) : Y.IdealSheafData := (m i).ker ^ (n i).toNat
    change (∏ i : R, f (r i)) = ∏ i, f i
    calc
      _ = ∏ i ∈ Finset.univ.image r, f i :=
        (Finset.prod_image (f := f) (s := Finset.univ) hr.injOn).symm
      _ = _ := by
        apply Finset.prod_subset (Finset.subset_univ _)
        intro i _ hi
        have hNot : i ∉ Set.range r := by
          rintro ⟨j,rfl⟩
          exact hi (Finset.mem_image_of_mem r (Finset.mem_univ j))
        change (m i).ker ^ (n i).toNat = 1
        rw [hZero i hNot,pow_zero]
  refine ⟨hCart,hCartR,hRep,hRepR,?_,?_⟩
  · intro M hM
    obtain ⟨E,_,_⟩ := hKernel M hM
    exact ⟨E⟩
  · intro N hN
    obtain ⟨E,_,_⟩ := hKernelR N hN
    let P : Y.IdealSheafData → Prop := fun J' =>
      Nonempty (Γ(N.obj,⊤) ≃ₗ[k] Γ(siteTensor Q J'.sheaf,⊤))
    have hp : P KR := ⟨E⟩
    exact (congrArg P hKR).mp hp

end
end BiranII.NativeOfficialMarkedRetainedLineComparison
