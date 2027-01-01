import EPIActualRigidNormal
import TauCeti.AlgebraicGeometry.LineBundle.Pullback.Dual

/-! The actual normal line of the effective Cartier divisor. Its defining
conormal is the pullback of the ideal, so the target is explicitly its
dual. The comparison with the restricted line does not choose a basis. -/
namespace EPI.ActualNormalConnecting
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualSiteTensorSection EPI.ActualOpenDualFrame
open TauCeti.AlgebraicGeometry (InvertibleSheaf LineBundleClass)
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable {X : Scheme.{u}} {M : X.Modules}

abbrev conormal (I : X.IdealSheafData) := restricted I I.sheaf
abbrev normal (I : X.IdealSheafData) : I.subscheme.Modules := (conormal I).dual

open TauCeti.AlgebraicGeometry.LineBundleClass (mk mk_eq_mk_iff inv_mk)

theorem normal_iso [IsIntegral X] (hM : HasNativeCofinalFrames M)
    {s : Γ(M,⊤)} (hs : s ≠ 0) :
    Nonempty (restricted (cut hM s) M ≅ normal (cut hM s)) := by
  let L := bundle M hM
  let t : Γ(L.obj,⊤) := s
  have h : t ≠ 0 := hs
  let I := L.zeroIdealSheaf t
  let J := (L.isEffectiveCartier_zeroIdealSheaf h).toInvertibleSheaf
  have a : mk J = (mk L)⁻¹ := L.mk_toInvertibleSheaf_zeroIdealSheaf h
  have e : mk L = mk (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual J) := by
    rw [← inv_mk,a,inv_inv]
  obtain ⟨b⟩ := mk_eq_mk_iff.mp e
  let v := TauCeti.AlgebraicGeometry.InvertibleSheaf.pullbackDualIso I.subschemeι J
  exact ⟨(pullback I.subschemeι).mapIso b ≪≫ (ObjectProperty.ι _).mapIso v⟩

variable (k : Type u) [Field k] [X.Over (Spec (CommRingCat.of k))]

def toNormal (I : X.IdealSheafData) (M : X.Modules) (e : restricted I M ≅ normal I) (n : ℕ) :
    let _ := overClosed k I
    Cohomology M n →ₗ[k] Cohomology (normal I) n := by
  let _ := overClosed k I
  exact (cohomologyBaseLinearEquivOfIso k e n).toLinearMap.comp (restriction k I M n)

theorem toNormal_bijective [IsIntegral X] (r : Acyclic X) (hM : HasNativeCofinalFrames M)
    {s : Γ(M,⊤)} (hs : s ≠ 0) (e : restricted (cut hM s) M ≅ normal (cut hM s))
    (n : ℕ) : Function.Bijective (toNormal k (cut hM s) M e (n+1)) := by
  let _ := overClosed k (cut hM s)
  exact (cohomologyBaseLinearEquivOfIso k e (n+1)).bijective.comp
    (normal_restriction k r hM hs n)

theorem rigid_normal [IsIntegral X] (r : Acyclic X) (hM : HasNativeCofinalFrames M)
    (h : Module.finrank k Γ(M,⊤) = 1)
    {s : Γ(M,⊤)} (hs : s ≠ 0) : Subsingleton (Cohomology (normal (cut hM s)) 0) := by
  obtain ⟨e⟩ := normal_iso hM hs
  exact (Scheme.Modules.subsingleton_cohomology_congr e 0).mp (normal_zero k r M hM h hs)

end
end EPI.ActualNormalConnecting
