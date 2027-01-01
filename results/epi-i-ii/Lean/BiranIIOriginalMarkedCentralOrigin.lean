import BiranIIActualDNCMarkedSchemeSection

/-! Exact parameter-zero specialization of the already defined local τ-Rees
section. The image in the original two-variable base is the origin, while the
two τ-chart ratios recover the chosen direction q after reduction. This is not
identification of an indexed global mark on a surface. -/
namespace BiranII.OriginalMarkedCentralOrigin

open AlgebraicGeometry CategoryTheory MvPolynomial

set_option autoImplicit false

noncomputable section
universe u

variable {R : Type u} [CommRing R] (τ : R) (q : Fin 2 → R)

theorem actual_marked_specialization_base_ring :
    (Ideal.Quotient.mk (Ideal.span ({τ} : Set R))).comp
      (eval₂Hom (RingHom.id R) (fun j : Fin 2 => τ * q j)) =
    eval₂Hom (Ideal.Quotient.mk (Ideal.span ({τ} : Set R)))
      (fun _ : Fin 2 => 0) := by
  let μ := Ideal.Quotient.mk (Ideal.span ({τ} : Set R))
  have hτzero : μ τ = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  apply MvPolynomial.ringHom_ext
  · intro r
    change μ (eval₂Hom (RingHom.id R) (fun j : Fin 2 => τ * q j) (C r)) =
      eval₂Hom μ (fun _ : Fin 2 => 0) (C r)
    exact (congrArg μ
      (eval₂Hom_C (RingHom.id R) (fun j : Fin 2 => τ * q j) r)).trans
      (eval₂Hom_C μ (fun _ : Fin 2 => 0) r).symm
  · intro i
    change μ (eval₂Hom (RingHom.id R) (fun j : Fin 2 => τ * q j) (X i)) =
      eval₂Hom μ (fun _ : Fin 2 => 0) (X i)
    calc
      _ = μ (τ * q i) :=
        congrArg μ (eval₂Hom_X' (RingHom.id R) (fun j : Fin 2 => τ * q j) i)
      _ = 0 := by rw [map_mul, hτzero, zero_mul]
      _ = _ := (eval₂Hom_X' μ (fun _ : Fin 2 => 0) i).symm

variable [IsDomain R] (hτ : τ ≠ 0)

theorem actual_marked_specialization_ratio (i : Fin 2) :
    ((Ideal.Quotient.mk (Ideal.span ({τ} : Set R))).comp
        (firstDNCMarkedTauChartEval τ hτ q)) (firstDNCActualRatio τ hτ i) =
      Ideal.Quotient.mk (Ideal.span ({τ} : Set R)) (q i) :=
  congrArg (Ideal.Quotient.mk (Ideal.span ({τ} : Set R)))
    (firstDNCMarkedTauChartEval_ratio τ hτ q i)

theorem actual_marked_specialization_original_projection :
    (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span ({τ} : Set R)))) ≫
        firstDNCMarkedSectionInFirstBlowup τ hτ q) ≫
      reesProjToBaseSpec (firstDNCOriginalCenter τ) =
    Spec.map (CommRingCat.ofHom (eval₂Hom
      (Ideal.Quotient.mk (Ideal.span ({τ} : Set R))) (fun _ : Fin 2 => 0))) := by
  rw [Category.assoc, firstDNCMarkedSection_comp_originalProjection,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact congrArg
    (fun f : firstDNCPoly R →+* (R ⧸ Ideal.span ({τ} : Set R)) =>
      Spec.map (CommRingCat.ofHom f)) (actual_marked_specialization_base_ring τ q)

end
end BiranII.OriginalMarkedCentralOrigin
