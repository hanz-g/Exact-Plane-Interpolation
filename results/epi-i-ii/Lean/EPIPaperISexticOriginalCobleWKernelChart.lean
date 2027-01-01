import EPIPaperISexticOriginalCobleSeamChart

/-! Original §13.3 local one-arm kernel. The source is the genuine
two-arm affine ring already constructed. Restricting its W-zero
sections to the old arm is exactly its actual seam principal ideal. -/
noncomputable section
namespace EPIPaperISexticProj
open Polynomial
universe u
variable (K : Type u) [Field K]

local instance originalCobleSeamOldKernelRing : CommRing (OriginalCobleSeamRing K) :=
  inferInstanceAs (CommRing (Polynomial (Polynomial (Polynomial K))))

abbrev OriginalCobleSeamOldArm :=
  OriginalCobleSeamRing K ⧸ originalCobleSeamStrictArmIdeal K

/-- The same parameter v on the old strict component; v=0 is
its boundary with W. -/
def originalCobleSeamStrictNormal : OriginalCobleSeamOldArm K :=
  Ideal.Quotient.mk (originalCobleSeamStrictArmIdeal K) Polynomial.X

private theorem originalCobleWSpan_mem (f : OriginalCobleSeamRing K) :
    f ∈ originalCobleSeamRuledArmIdeal K ↔ (Polynomial.X : OriginalCobleSeamRing K) ∣ f :=
  Ideal.mem_span_singleton (x := f) (y := (Polynomial.X : OriginalCobleSeamRing K))

theorem originalCobleWKernel_strict_image_iff (t : OriginalCobleSeamOldArm K) :
    (∃ s : OriginalCobleSeamSpecialFiber K, originalCobleSeamToRuledArm K s = 0 ∧
      originalCobleSeamToStrictArm K s = t) ↔ originalCobleSeamStrictNormal K ∣ t := by
  constructor
  · rintro ⟨s, hs, hst⟩
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective s
    have hs' : Ideal.Quotient.mk (originalCobleSeamRuledArmIdeal K) p = 0 := hs
    have hm := Ideal.Quotient.eq_zero_iff_mem.mp hs'
    obtain ⟨r,hr⟩ := (originalCobleWSpan_mem K p).mp hm
    refine ⟨Ideal.Quotient.mk (originalCobleSeamStrictArmIdeal K) r, ?_⟩
    have ht : Ideal.Quotient.mk (originalCobleSeamStrictArmIdeal K) p = t := hst
    exact ht.symm.trans ((congrArg (Ideal.Quotient.mk (originalCobleSeamStrictArmIdeal K)) hr).trans
      (map_mul (Ideal.Quotient.mk (originalCobleSeamStrictArmIdeal K)) Polynomial.X r))
  · rintro ⟨u, hu⟩
    obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective u
    refine ⟨Ideal.Quotient.mk (originalCobleSeamSpecialIdeal K) (Polynomial.X*r), ?_, ?_⟩
    · change Ideal.Quotient.mk (originalCobleSeamRuledArmIdeal K) (Polynomial.X*r) = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr
        ((originalCobleWSpan_mem K (Polynomial.X*r)).mpr ⟨r,rfl⟩)
    · change Ideal.Quotient.mk (originalCobleSeamStrictArmIdeal K) (Polynomial.X*r) = t
      exact (map_mul (Ideal.Quotient.mk (originalCobleSeamStrictArmIdeal K)) Polynomial.X r).trans hu.symm

/-- A section killed on the W arm is uniquely determined by its
seam-vanishing section on the old arm. This is the local kernel
identification, not vanishing of global old sections. -/
def originalCobleWKernelEquivOldSeamIdeal :
    {s : OriginalCobleSeamSpecialFiber K // originalCobleSeamToRuledArm K s = 0} ≃
      {t : OriginalCobleSeamOldArm K // originalCobleSeamStrictNormal K ∣ t} :=
  Equiv.ofBijective
    (fun s => ⟨originalCobleSeamToStrictArm K s.1,
      (originalCobleWKernel_strict_image_iff K _).mp ⟨s.1,s.2,rfl⟩⟩)
    (by
      constructor
      · intro s u h
        apply Subtype.ext
        apply originalCobleSeamArmRestrictions_injective K
        exact Prod.ext (s.2.trans u.2.symm) (congrArg Subtype.val h)
      · intro t
        obtain ⟨s,h₀,h₁⟩ := (originalCobleWKernel_strict_image_iff K _).mpr t.2
        exact ⟨⟨s,h₀⟩, Subtype.ext h₁⟩)

theorem originalCobleWKernelEquivOldSeamIdeal_read
    (s : {t : OriginalCobleSeamSpecialFiber K // originalCobleSeamToRuledArm K t = 0}) :
    (originalCobleWKernelEquivOldSeamIdeal K s).1 = originalCobleSeamToStrictArm K s.1 := rfl

end EPIPaperISexticProj
