import BiranIIOriginalFirstPrebaseActualAxisChartBundle

/-! In the genuine actual chart Cartesian square, the two specified
polynomial coordinate axes are the native pivot and original τT/(xT);
not an arbitrary association between coordinate charts. -/
namespace BiranII.OriginalFirstPrebaseActualAxisReadback
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSurfaceAffineLabel BiranII.OriginalSurfaceAffineZeroMark
open BiranII.OriginalSurfaceAffineParameterOpen BiranII.OriginalFiniteSurfaceCenterOnOwnChart
open BiranII.OriginalFirstCenterChartRees BiranII.OriginalFirstPrebaseCoordinateCoeff
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w

variable {k A : Type u} [Field k] [CommRing A] [Algebra k A] {Y : Scheme.{u}}
variable (π : Y ⟶ Spec (CommRingCat.of k))
variable {ι : Type w} [Finite ι]
variable (p : ι → (Spec (CommRingCat.of k) ⟶ Y))
variable (hbase : ∀ i, p i ≫ π = 𝟙 (Spec (CommRingCat.of k)))
variable (i : ι)
variable (v : Spec (CommRingCat.of A) ⟶ Y) [IsOpenImmersion v]
variable (hv : v ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k A)))
variable (I : (pullback π (originalParameterProjection k)).IdealSheafData)
variable (hI : I = ⨅ l, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) l).ker)
variable (avoid : ∀ l, l ≠ i → Disjoint (Set.range v) (Set.range (p l)))
variable (hp : Set.range (p i) ⊆ Set.range v)

local notation "J" => (originalFirstCenterChartIdeal (v := v) (π := π) (hv := hv) (I := I))
local notation "ρ" => (originalSurfaceAffinePointCoeff
  (v := v) (p := p i) (π := π) (hp := hp) (hv := hv) (hpk := hbase i))


open BiranII.OriginalFirstPrebaseCoordinateCenter
open BiranII.OriginalFirstPrebaseActualAxisChartBundle

theorem actual_original_first_prebase_cartesian_axes_readback
    (coord : MvPolynomial (Fin 2) k →ₐ[k] A)
    (hKer : RingHom.ker (AlgHom.toRingHom ρ) =
      Ideal.span (Set.range fun a : Fin 2 => coord (MvPolynomial.X a)))
    (_hEtale : Etale (Spec.map (CommRingCat.ofHom (AlgHom.toRingHom coord)))) (pivot : Fin 2) :
    let P := MvPolynomial (Option (Fin 2)) k
    let S := Polynomial A
    let F : P →+* S := originalFirstPrebaseCoordinateCoeff coord
    let x : P := MvPolynomial.X (some pivot)
    let xS : S := F x
    let K : Ideal P := Ideal.span (MvPolynomial.X '' (Set.univ : Set (Option (Fin 2))))
    let hx : x ∈ K := Ideal.subset_span ⟨some pivot, Set.mem_univ _, rfl⟩
    let he : K.map F = J := actual_original_first_prebase_local_center_is_coordinate_extension
      (π := π) (p := p) (hbase := hbase) (i := i) (v := v) (hv := hv) (I := I)
      (hI := hI) (avoid := avoid) (hp := hp) coord hKer
    let hX : xS ∈ J := he ▸ Ideal.mem_map_of_mem F hx
    let G := reesAlgebra.grade J
    let H := HomogeneousLocalization.Away G (reesAlgebra.monomialDegreeOne hX)
    let c : S →+* H := algebraMap S H
    let f : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of P) :=
      Spec.map (CommRingCat.ofHom F)
    let sub : P →+* P := (TauCeti.coordinateBlowupSubst (R := k)
      (Set.univ : Set (Option (Fin 2))) (some pivot)).toRingHom
    let hτ := actual_first_center_chart_tau_mem (v := v) (π := π) (hv := hv) (p := p)
      (hbase := hbase) (i := i) (I := I) (avoid := avoid) (hI := hI) (hp := hp)
    let s : H := HomogeneousLocalization.Away.mk G
      (reesAlgebra.monomialDegreeOne_mem_grade hX) 1
      (reesAlgebra.monomialDegreeOne hτ)
      (by simpa using reesAlgebra.monomialDegreeOne_mem_grade hτ)
    ∀ η : P →+* H,
      IsPullback (Spec.map (CommRingCat.ofHom c)) (Spec.map (CommRingCat.ofHom η))
        f (Spec.map (CommRingCat.ofHom sub)) →
      η x = c xS ∧ η (MvPolynomial.X none) = s := by
  intro P S F x xS K hx he hX G H c f sub hτ s η hC
  have hBundled : CommRingCat.ofHom F ≫ CommRingCat.ofHom c =
      CommRingCat.ofHom sub ≫ CommRingCat.ofHom η :=
    Spec.map_injective (by simpa only [Spec.map_comp] using hC.w)
  have hRing : c.comp F = η.comp sub :=
    congrArg (fun a : CommRingCat.of P ⟶ CommRingCat.of H => a.hom) hBundled
  have read (b : P) : c (F b) = η (sub b) := RingHom.congr_fun hRing b
  have hPivot : sub x = x :=
    TauCeti.coordinateBlowupSubst_X_pivot (R := k) (Set.univ : Set (Option (Fin 2))) (some pivot)
  have hXread : η x = c xS := ((read x).trans (congrArg η hPivot)).symm
  let τP : P := MvPolynomial.X none
  let τS : S := Polynomial.X
  have hτP : sub τP = τP * x :=
    TauCeti.coordinateBlowupSubst_X_of_mem (R := k) (Set.univ : Set (Option (Fin 2)))
      (some pivot) (Set.mem_univ (none : Option (Fin 2))) (by simp)
  have hτS : F τP = τS := actual_original_first_prebase_coordinate_parameter coord
  have hEquation : c xS * η τP = c τS := by
    have hLeft := (congrArg c hτS).symm.trans (read τP)
    exact ((mul_comm (c xS) (η τP)).trans
      ((congrArg (η τP * ·) hXread.symm).trans
        ((map_mul η τP x).symm.trans ((congrArg η hτP).symm.trans hLeft.symm))))
  let L := Localization.Away xS
  let H' := Ideal.affineBlowup J xS L
  let E : H ≃ₐ[S] H' := reesAlgebra.awayEquivAffineBlowup L hX
  let g : H →ₐ[S] H' := E.toAlgHom
  let q : H' := ⟨TauCeti.Localization.divBy τS xS, Ideal.divBy_mem_affineBlowup hτ⟩
  have hq : g s = q :=
    reesAlgebra.awayEquivAffineBlowup_apply_mk_monomialDegreeOne L hX hτ
  have hCoeff (z : S) : g (c z) = algebraMap S H' z := by
    change g (algebraMap S H z) = algebraMap S H' z
    exact AlgHom.commutes g z
  have h₁ : algebraMap S H' xS * g (η τP) = algebraMap S H' τS :=
    (congrArg (· * g (η τP)) (hCoeff xS).symm).trans
      ((map_mul g _ _).symm.trans ((congrArg g hEquation).trans (hCoeff τS)))
  have h₂ : algebraMap S H' xS * q = algebraMap S H' τS :=
    Ideal.algebraMap_mul_algHom_divBy (I := J) (a := xS) (S := L)
      (AlgHom.id S H') hτ
  have hreg : IsLeftRegular (algebraMap S H' xS) :=
    (Ideal.isRegular_algebraMap_affineBlowup (I := J) (a := xS) (S := L)).left
  have ht : g (η τP) = q := hreg (h₁.trans h₂.symm)
  exact ⟨hXread, E.injective (ht.trans hq.symm)⟩

end
end BiranII.OriginalFirstPrebaseActualAxisReadback
