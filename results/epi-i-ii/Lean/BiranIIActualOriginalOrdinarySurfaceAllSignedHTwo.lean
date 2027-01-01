import BiranIIActualOriginalOrdinarySurfaceOffFiniteMarks
import BiranIINativeOfficialOrdinaryMarkedSignedEuler
import BiranIIJointOrdinarySmoothMarks
import BiranIIProjectiveRees
import TauCeti.AlgebraicGeometry.Blowup.Modification
import EPIPaperICommonNefMultiply

/-! Paper II, Proposition 4.3: the top cohomology step for the actual marked blowup of an
arbitrary smooth integral projective surface. Every integer weight is allowed, without
truncating the signed class. Nonnegative weights have the native higher-cohomology comparison.
Adding effective exceptional divisors decreases H². The geometric output is again the same
smooth projective surface, so the statement applies repeatedly to infinitely near points. -/
namespace BiranII.JointOrdinary
open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.LineBundleClass
open BiranII.NativeOfficialOrdinaryMarkedSignedEuler
open BiranII.NativeOfficialOrdinaryMarkedSignedNormalization
open BiranII.NativeOfficialOrdinaryMarkedSignedChart
open EPI.Incidence.Coble.GeometricNef
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u w

theorem actual_original_ordinary_surface_all_signed_hTwo
    {k : Type u} [Field k] {Y : Scheme.{u}} [IsIntegral Y]
    (π : Y ⟶ Spec (.of k)) [IsProper π] [SmoothOfRelativeDimension 2 π]
    (hProj : let _ : Y.Over (Spec (.of k)) := ⟨π⟩; Y.IsProjectiveOver k)
    {ι : Type w} [Fintype ι] (p : ι → (Spec (.of k) ⟶ Y))
    (hp : ∀ i, p i ≫ π = 𝟙 (Spec (.of k)))
    (distinct : Function.Injective (fun i => p i (⊥ : PrimeSpectrum k)))
    (D₀ : InvertibleSheaf Y) (h₂ : Subsingleton (Cohomology D₀.obj 2)) :
    let I : Y.IdealSheafData := ⨅ i, (p i).ker
    let X := I.blowup
    let β := I.blowupToBase
    let _ : Y.Over (Spec (.of k)) := ⟨π⟩
    let _ : X.Over (Spec (.of k)) := ⟨β ≫ π⟩
    ∃ (hCart : ∀ i, ((p i).ker.comap β).IsEffectiveCartier),
      IsIntegral X ∧ IsProper (β ≫ π) ∧ SmoothOfRelativeDimension 2 (β ≫ π) ∧
      X.IsProjectiveOver k ∧
      ∀ n : ι → ℤ,
        let B := LineBundleClass.pullback β (mk D₀) *
          (∏ i, mk (hCart i).toInvertibleSheaf ^ n i)
        betti k B 2 = 0 ∧
          ∀ L : InvertibleSheaf X, mk L = B → Subsingleton (Cohomology L.obj 2) := by
  classical
  intro I X β overY overX
  let _ : Y.Over (Spec (.of k)) := overY
  let _ : X.Over (Spec (.of k)) := overX
  let _ : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian π
  let _ : IsProper β := I.isProper_blowupToBase_of_isLocallyNoetherian
  let _ : β.IsOver (Spec (.of k)) := ⟨rfl⟩
  let _ : Y.IsProjectiveOver k := hProj
  have hProjX : X.IsProjectiveOver k := I.isProjectiveOver_blowup k
  have hProper : IsProper (β ≫ π) := inferInstance
  have hOff : (I.support.compl : Set ↥Y).Nonempty :=
    actual_original_surface_off_finite_marks_nonempty π p hp distinct
  have hSupp : I.support ≠ ⊤ := by
    intro h
    obtain ⟨y,hy⟩ := hOff
    change y ∉ I.support at hy
    exact hy ((congrArg (fun U : TopologicalSpace.Closeds Y => y ∈ U) h).mpr
      (show y ∈ (⊤ : TopologicalSpace.Closeds Y) from Set.mem_univ y))
  have hInt : IsIntegral X := I.isIntegral_blowup hSupp
  have hSmooth : SmoothOfRelativeDimension 2 (β ≫ π) := smooth_marks π p hp distinct
  let _ : IsIntegral X := hInt
  let _ : SmoothOfRelativeDimension 2 (β ≫ π) := hSmooth
  let _ : X.IsProjectiveOver k := hProjX
  let _ : IsProper (X ↘ Spec (.of k)) := hProper
  have hDim : topologicalKrullDim X ≤ 2 :=
    (topologicalKrullDim_eq_of_smoothOfRelativeDimension (β ≫ π) (n := 2)).le
  have hCart (i : ι) : ((p i).ker.comap β).IsEffectiveCartier := by
    obtain ⟨_A,_alg,_v,_ρ,_coord,_hOpen,_hρ,_hKer,_hEt,_l,_hL,_HC,hC,_hTw,_hClass⟩ :=
      actual_native_official_ordinary_marked_signed_chart π p hp distinct i
    exact hC i
  refine ⟨hCart,hInt,hProper,hSmooth,hProjX,?_⟩
  intro n B
  let vI (i : ι) : ℤ := ((n i).toNat : ℤ)
  let vNeg (i : ι) : ℕ := (-n i).toNat
  have hv (i : ι) : -1 ≤ vI i := by
    dsimp [vI]
    omega
  have hFr := EPI.ExtRow.Thickening.frames_line D₀
  obtain ⟨hCart',M,hClass,_hFrame,_hFinite,hHigher,_hEuler,_hDouble⟩ :=
    actual_native_official_ordinary_marked_signed_euler π p hp distinct hOff D₀.obj hFr vI hv
  have hCartEq : hCart' = hCart := Subsingleton.elim _ _
  subst hCart'
  let E (i : ι) : X.IdealSheafData := (p i).ker.comap β
  let A (i : ι) : LineBundleClass X := mk (hCart i).toInvertibleSheaf
  let L₀ : LineBundleClass X := LineBundleClass.pullback β (mk D₀)
  have hClass' : mk M = L₀ * (∏ i, A i ^ vI i) := hClass
  have hM0 : betti k (mk M) 2 = 0 := by
    rw [betti_mk]
    let _ : Subsingleton (Cohomology D₀.obj 2) := h₂
    let e : Cohomology M.obj 2 ≃ₗ[k] Cohomology D₀.obj 2 := Classical.choice (hHigher 0)
    exact e.finrank_eq.trans Module.finrank_zero_of_subsingleton
  let Jneg : X.IdealSheafData := ∏ i, E i ^ vNeg i
  let hJneg : Jneg.IsEffectiveCartier :=
    TauCeti.isEffectiveCartier_prod (s := Finset.univ)
      (fun i _ => TauCeti.isEffectiveCartier_pow (hCart i) (vNeg i))
  have hNeg : mk hJneg.toInvertibleSheaf = ∏ i, A i ^ (vNeg i : ℤ) :=
    actual_cartier_product_nat_class E hCart vNeg
  have hProd : (∏ i, A i ^ n i) * (∏ i, A i ^ (vNeg i : ℤ)) =
      ∏ i, A i ^ vI i := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    have hZ : n i + (vNeg i : ℤ) = vI i := by
      dsimp [vNeg,vI]
      omega
    rw [← zpow_add,hZ]
  have hEq : B * mk hJneg.toInvertibleSheaf = mk M := by
    calc
      B * mk hJneg.toInvertibleSheaf =
          L₀ * ((∏ i, A i ^ n i) * (∏ i, A i ^ (vNeg i : ℤ))) := by
        change (L₀ * (∏ i, A i ^ n i)) * mk hJneg.toInvertibleSheaf = _
        rw [hNeg,mul_assoc]
      _ = L₀ * (∏ i, A i ^ vI i) := congrArg (fun x : LineBundleClass X => L₀*x) hProd
      _ = mk M := hClass'.symm
  have hBound := (EPI.Incidence.Coble.GeometricNef.subtract k hDim hJneg B).2
  rw [hEq,hM0] at hBound
  have hZero : betti k B 2 = 0 := Nat.eq_zero_of_le_zero hBound
  refine ⟨hZero,?_⟩
  intro L hL
  let _ : Module.Finite k (Cohomology L.obj 2) := finite_cohomology_of_isProper k L.obj 2
  apply (Module.finrank_eq_zero_iff_of_free k _).mp
  rw [← betti_mk,hL]
  exact hZero

end
end BiranII.JointOrdinary
