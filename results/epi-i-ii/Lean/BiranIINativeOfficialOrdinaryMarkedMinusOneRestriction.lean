import BiranIINativeOfficialOrdinaryMarkedSignedChart
import BiranIINativeEtaleMarkedExceptionalMinusOne
import BiranIINativePullbackTrivialOnFrame
import BiranIINativeCofinalLineOfficialInvertible
import BiranIINativeClosedLineSourceIso

/-! Actual global restriction for a signed marked line with weight -1
at the given original j. The same pruned chart v, rho and native Rees
chart l of the signed-class theorem are used to form the actual
exceptional fibre. The base Q is arbitrary cofinally framed, so this
applies to the first or second ordinary stage. No vanishing premise
or assumed signed trace. An actual representative of the exact signed
Picard product is chosen by the official surjectivity theorem. -/
namespace BiranII.NativeOfficialOrdinaryMarkedMinusOneRestriction
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.LineBundleClass
open EPI.ActualOpenDualFrame
open BiranII.NativeOfficialOrdinaryMarkedSignedChart
open BiranII.NativeEtaleMarkedExceptionalMinusOne
open BiranII.NativePullbackTrivialOnFrame BiranII.NativeCofinalLineOfficialInvertible
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u w
variable {k : Type u} [Field k] {Y : Scheme.{u}}
variable (π : Y ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 2 π] [IsSeparated π]
variable {ι : Type w} [Fintype ι] (m : ι → (Spec (CommRingCat.of k) ⟶ Y))
variable (hbase : ∀ i, m i ≫ π = 𝟙 (Spec (CommRingCat.of k)))
include π hbase

theorem actual_native_official_ordinary_marked_minus_one_restriction
    (distinct : Function.Injective (fun i => m i (⊥ : PrimeSpectrum k))) (j : ι)
    (Q : Y.Modules) (hQ : HasNativeCofinalFrames Q)
    (n : ι → ℤ) (hn : n j = -1) :
    let I : Y.IdealSheafData := ⨅ i, (m i).ker
    let X := I.blowup
    let β := I.blowupToBase
    let E (i : ι) := (m i).ker.comap β
    let QB : InvertibleSheaf Y := ⟨Q,actual_native_cofinal_line_isInvertible Q hQ⟩
    ∃ (hCart : ∀ i, (E i).IsEffectiveCartier) (M : InvertibleSheaf X)
      (R : Scheme.{u}) (r : R ⟶ X) (r₀ : R ⟶ Spec (CommRingCat.of k)),
      mk M = LineBundleClass.pullback β (mk QB) *
        (∏ i, mk (hCart i).toInvertibleSheaf ^ n i) ∧
      IsPullback r r₀ β (m j) ∧ IsClosedImmersion r ∧ r.ker = E j ∧
      ∀ q : ℕ, Subsingleton (Cohomology ((Scheme.Modules.pullback r).obj M.obj) q) := by
  classical
  intro I X β E QB
  obtain ⟨A,alg,v,ρ,coord,_hOpen,hρ,hKer,hEt,l,_hL,HC,hCart,hTw,hClass⟩ :=
    actual_native_official_ordinary_marked_signed_chart π m hbase distinct j
  let _ : Algebra k A := alg
  let J : Ideal A := RingHom.ker ρ.toRingHom
  let S := A ⧸ J
  let G := reesAlgebra.grade J
  obtain ⟨r,hPB,hZero,e,he⟩ :=
    actual_native_etale_marked_exceptional_minus_one coord ρ hKer hEt
  let P := projectiveLine S
  let πP := P ↘ Spec (CommRingCat.of S)
  let q := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))
  let iR : P ⟶ X := r ≫ l
  let r₀ : P ⟶ Spec (CommRingCat.of k) := πP ≫ e.inv
  have hpaste : IsPullback iR πP β (q ≫ v) := hPB.paste_horiz HC.flip
  have hq : e.hom ≫ (q ≫ v) = m j :=
    (Category.assoc _ _ _).symm.trans ((congrArg (fun f => f ≫ v) he).trans hρ)
  have H : IsPullback iR r₀ β (m j) := by
    refine hpaste.of_iso' (Iso.refl _) (Iso.refl _) e (Iso.refl _) ?_ ?_ ?_ ?_
    · simp
    · simp [r₀]
    · simp
    · simpa only [Iso.refl_hom,Category.comp_id] using hq
  let _ : IsClosedImmersion (m j) := isClosedImmersion_of_comp_eq_id π (m j) (hbase j)
  let _ : IsClosedImmersion iR :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback H.flip inferInstance
  have hk : iR.ker = E j := ker_eq_comap_of_isPullback (m j) H
  let B : LineBundleClass X := LineBundleClass.pullback β (mk QB) *
    (∏ i, mk (hCart i).toInvertibleSheaf ^ n i)
  obtain ⟨M,hM⟩ := (LineBundleClass.mk_surjective (X := X)) B
  obtain ⟨ePoint⟩ := actual_native_point_fibre_trivial (m j) Q hQ
  have hPoint : LineBundleClass.pullback (m j) (mk QB) = 1 := by
    rw [pullback_mk,mk_eq_one_iff,InvertibleSheaf.pullback_obj_obj]
    exact ⟨ePoint⟩
  have hBase : LineBundleClass.pullback iR (LineBundleClass.pullback β (mk QB)) = 1 := by
    rw [pullback_comp,H.w,← pullback_comp,hPoint,pullback_one]
  let T : InvertibleSheaf (Proj G) := ⟨Proj.twistingSheaf G (-1),hTw (-1)⟩
  have hClassR : LineBundleClass.pullback iR (mk M) = LineBundleClass.pullback r (mk T) := by
    rw [hM]
    change LineBundleClass.pullback iR (LineBundleClass.pullback β (mk QB) *
      (∏ i, mk (hCart i).toInvertibleSheaf ^ n i)) = _
    rw [pullback_mul,hBase,one_mul]
    change LineBundleClass.pullback (r ≫ l) (∏ i, mk (hCart i).toInvertibleSheaf ^ n i) = _
    rw [← pullback_comp,hClass n,hn]
  have hIso : Nonempty ((Scheme.Modules.pullback iR).obj M.obj ≅
      (Scheme.Modules.pullback r).obj (Proj.twistingSheaf G (-1))) := by
    simpa only [pullback_mk,mk_eq_mk_iff,InvertibleSheaf.pullback_obj_obj,T] using hClassR
  obtain ⟨eLine⟩ := hIso
  refine ⟨hCart,M,P,iR,r₀,hM,H,inferInstance,hk,?_⟩
  intro q'
  exact (Scheme.Modules.subsingleton_cohomology_congr eLine q').mpr (hZero q')

end
end BiranII.NativeOfficialOrdinaryMarkedMinusOneRestriction
