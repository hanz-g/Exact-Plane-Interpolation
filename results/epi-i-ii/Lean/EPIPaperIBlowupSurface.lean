import EPIPaperIBlowupCurve

/-! Identify the ambient surface chart too. In both comparisons the structural map out of the plane is fixed. -/
namespace EPI.Incidence.Coble.ModifiedChart
noncomputable section
set_option autoImplicit false
open EPI.Incidence.Coble.Seam EPI.Incidence.Coble.ReesChange
open EPI.Incidence.Coble.SeamFlat EPI.Incidence.Coble.SeamAffine
open EPI.Incidence.Coble.Reconstruct EPI.Incidence.Coble.Overlap
open EPI.Incidence.Coble.NodeLocal EPI.Incidence.Coble.LocalDisk
open Polynomial
variable {K : Type*} [Field K] {m : ℕ} {S : Expansion K m} {i : Face}
variable {A B : Type*} [CommRing A] [CommRing B] {x y : A}

abbrev SurfaceChart (S : Expansion K m) (i : Face) := Native (baseCentre S) (scale i S)
abbrev surfacePull (S : Expansion K m) (i : Face) := coeff (baseCentre S) (scale i S)
abbrev onSurface (S : Expansion K m) (i : Face) := baseMap (K:=K) (A:=Surface i S) (onFace i S)

theorem surface_regular {p : Plane K →+* A}
    (k : IsLeftRegular (p (scale i S))) (w : p (scale i S) ∣ p (other i S)) :
    OverMap (onSurface S i) p := by
  obtain ⟨ρ,⟨b,e⟩,l⟩ := ratio_regular k w
  obtain ⟨τ,t,u⟩ := hypersurface_lift e
  refine ⟨τ,?_,fun φ y => u φ ?_⟩
  · change baseMap (τ.comp (onFace i S)) = p
    exact (congrArg (fun q : Ambient K →+* A => baseMap q) t).trans b
  apply l
  exact ⟨y,by rw [RingHom.comp_apply,onFace_zero,map_zero]⟩

theorem on_surface (a : residualBase S ≠ 0) (i : Face) :
    IsLeftRegular (onSurface S i (scale i S)) ∧ onSurface S i (scale i S) ∣ onSurface S i (other i S) := by
  have : IsDomain (Surface i S) := surface_domain a i
  refine ⟨?_,⟨onFace i S X,((equation _ _ _).mp (onFace_zero i S)).symm⟩⟩
  refine (IsRegular.of_ne_zero (R:=Surface i S) (show onSurface S i (scale i S) ≠ 0 from ?_)).left
  exact fun l => scale_ne a i ((plane_injective a i) (l.trans (map_zero _).symm))

theorem ambient_native (a : residualBase S ≠ 0) (i : Face) :
    ∃ E : Surface i S ≃+* SurfaceChart S i, ∀ b, E (onSurface S i b) = surfacePull S i b := by
  obtain ⟨l,r⟩ := on_surface a i
  obtain ⟨p,q⟩ := native_values (turn S i)
  obtain ⟨E,w,_⟩ := by_universal_property _ _
    (surface_regular l r) (native_pair (turn S i) p q) (surface_regular p q)
    (native_pair (turn S i) l r)
  exact ⟨E,w⟩

end
end EPI.Incidence.Coble.ModifiedChart
