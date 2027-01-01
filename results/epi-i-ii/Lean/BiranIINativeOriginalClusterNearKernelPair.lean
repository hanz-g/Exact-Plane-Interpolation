import BiranIINativeOriginalClusterNearRegularity

/-! The actual native direction-evaluation kernel is identified
using the already onto polynomial-to-native Rees ring map. This
avoids elaborating the inverse equivalence/comap telescope and
keeps the literal same selected near mark after localization. -/
namespace BiranII.NativeOriginalClusterNearKernelPair
open EPIOneMarkedRees
open EPI.Incidence.Coble.PlaneBlowup
open BiranII.NativeOriginalFirstDirectionMark
open BiranII.NativeOriginalMovingDirectionPrincipalChart
open BiranII.NativeOriginalMovingDirectionPrincipalRoster
open BiranII.NativeOriginalClusterNearRegularPair
set_option autoImplicit false
noncomputable section
universe u
variable {k : Type u} [Field k]

private theorem kernel_pair_of_surjective
    {A B F : Type u} [CommRing A] [CommRing B] [CommRing F]
    (n : A →+* B) (ρ : B →+* F) (v : A →+* F)
    (hn : Function.Surjective n) (hComp : ρ.comp n = v)
    (a b : A) (r g : B) (hK : v.ker = Ideal.span ({a,b} : Set A))
    (hr : n a = r) (hg : n b = g) :
    ρ.ker = Ideal.span ({r,g} : Set B) := by
  calc
    _ = (ρ.ker.comap n).map n := (Ideal.map_comap_of_surjective n hn _).symm
    _ = (RingHom.ker (ρ.comp n)).map n :=
      congrArg (Ideal.map n) (RingHom.comap_ker ρ n)
    _ = v.ker.map n := congrArg (fun f : A →+* F => f.ker.map n) hComp
    _ = (Ideal.span ({a,b} : Set A)).map n := congrArg (Ideal.map n) hK
    _ = Ideal.span ({n a,n b} : Set B) := by rw [Ideal.map_span,Set.image_pair]
    _ = _ := congrArg₂ (fun a b : B => Ideal.span ({a,b} : Set B)) hr hg

private theorem evaluation_comp_from_coordinates
    {B : Type u} [CommRing B] (n : R k →+* B) (ρ : B →+* k)
    (t : k) (hC : ∀ c : k, ρ (n (MvPolynomial.C c)) = c)
    (h0 : ρ (n (MvPolynomial.X (0 : Fin 2))) = 0)
    (h1 : ρ (n (MvPolynomial.X (1 : Fin 2))) = t) :
    ρ.comp n = MvPolynomial.eval (markCoordinate (0,t)) := by
  apply MvPolynomial.ringHom_ext
  · intro c
    exact (hC c).trans (MvPolynomial.eval_C c).symm
  · intro j
    fin_cases j
    · exact h0.trans ((MvPolynomial.eval_X (0 : Fin 2)).trans
        (show markCoordinate ((0 : k),t) (0 : Fin 2) = 0 from rfl)).symm
    · exact h1.trans ((MvPolynomial.eval_X (1 : Fin 2)).trans
        (show markCoordinate ((0 : k),t) (1 : Fin 2) = t from rfl)).symm

private theorem map_sub_read {A B : Type u} [CommRing A] [CommRing B]
    (f : A →+* B) (x y : A) (r g : B) (hx : f x = r) (hy : f y = g) :
    f (x-y) = r-g :=
  (map_sub f x y).trans (congrArg₂ (· - ·) hx hy)

private theorem marked_direction_pair (t : k) :
    RingHom.ker (MvPolynomial.eval (markCoordinate (0,t))) =
      Ideal.span ({markedGenerator (0,t) 0,markedGenerator (0,t) 1} : Set (R k)) := by
  have hEvalKer : RingHom.ker (MvPolynomial.eval (markCoordinate (0,t))) =
      markedIdeal (0,t) := by
    apply SetLike.ext
    intro z
    exact RingHom.mem_ker.trans (EPI.MarkedCenter.vanishes (0,t) z).symm
  rw [hEvalKer]
  change Ideal.span (Set.range (markedGenerator (0,t))) = _
  congr 1
  ext x
  constructor
  · rintro ⟨j,rfl⟩
    fin_cases j
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
  · intro hx
    rcases Set.mem_insert_iff.mp hx with h | h
    · exact ⟨0,h.symm⟩
    · exact ⟨1,(Set.mem_singleton_iff.mp h).symm⟩

/-- Actual unlocalized near-direction kernel, with the same radius
and translated slope as the strict original section readback. -/
theorem actual_native_near_direction_kernel_pair
    (p : k × k) (i : Fin 2) (t : k) :
    RingHom.ker (directionEval p i t) =
      Ideal.span ({radial p i,nativeNearSlopeShift p i t} : Set (NativeChart p i)) := by
  let B := NativeChart p i
  let n : R k →+* B := native p i
  let ρ : B →+* k := directionEval p i t
  let v : R k →+* k := MvPolynomial.eval (markCoordinate (0,t))
  have hC (a : k) : ρ (n (MvPolynomial.C a)) = a :=
    (congrArg ρ (native_C p i a)).trans
      ((actual_direction_eval_on_original_plane_coefficient p i t (MvPolynomial.C a)).trans
        (MvPolynomial.eval_C a))
  have hR : ρ (n (MvPolynomial.X (0 : Fin 2))) = 0 :=
    (congrArg ρ (native_r p i)).trans
      (actual_original_first_direction_mark k p i t).2.2.1
  have hS : ρ (n (MvPolynomial.X (1 : Fin 2))) = t :=
    (congrArg ρ (native_t p i)).trans
      (actual_original_first_direction_mark k p i t).2.2.2
  have hComp : ρ.comp n = v :=
    @evaluation_comp_from_coordinates k inferInstance B inferInstance n ρ t hC hR hS
  have h0P : markedGenerator (0,t) 0 = MvPolynomial.X (0 : Fin 2) := by
    change MvPolynomial.X (0 : Fin 2) - MvPolynomial.C (0 : k) = _
    rw [map_zero,sub_zero]
  have h0 : n (markedGenerator (0,t) 0) = radial p i :=
    (congrArg n h0P).trans (native_r p i)
  have h1 : n (markedGenerator (0,t) 1) = nativeNearSlopeShift p i t := by
    change n (MvPolynomial.X (1 : Fin 2) - MvPolynomial.C t) =
      EPI.Incidence.Coble.PlaneBlowup.slope p i - nativeCoeff p i (MvPolynomial.C t)
    exact @map_sub_read (R k) B inferInstance inferInstance n
      (MvPolynomial.X (1 : Fin 2)) (MvPolynomial.C t)
      (EPI.Incidence.Coble.PlaneBlowup.slope p i) (nativeCoeff p i (MvPolynomial.C t))
      (native_t p i) (native_C p i t)
  exact @kernel_pair_of_surjective (R k) B k inferInstance inferInstance inferInstance
    n ρ v (native_onto p i) hComp (markedGenerator (0,t) 0)
    (markedGenerator (0,t) 1) (radial p i) (nativeNearSlopeShift p i t)
    (marked_direction_pair t) h0 h1


private theorem mapped_kernel_pair {A B F : Type u} [CommRing A] [CommRing B] [CommRing F]
    (c : A →+* B) (ρ : A →+* F) (ρ' : B →+* F) (r g : A)
    (hLoc : ρ'.ker = ρ.ker.map c)
    (hPair : ρ.ker = Ideal.span ({r,g} : Set A)) :
    ρ'.ker = Ideal.span ({c r,c g} : Set B) := by
  calc
    _ = ρ.ker.map c := hLoc
    _ = (Ideal.span ({r,g} : Set A)).map c := congrArg (Ideal.map c) hPair
    _ = _ := by rw [Ideal.map_span,Set.image_pair]

/-- Exact localized kernel on the very same original direction mark
used for the first smooth exceptional curve and second pair chart. -/
theorem actual_native_localized_near_direction_kernel_pair
    (p : k × k) (i : Fin 2) (s : R k) (t : k)
    (hs : MvPolynomial.eval (markCoordinate p) s ≠ 0) :
    let A := DirectionPrincipalChart p i (nativeCoeff p i s)
    let c := localizedDirectionCoefficient p i (nativeCoeff p i s)
    let ρ' := localizedDirectionEval p i (nativeCoeff p i s) t
      (actual_direction_base_separator_nonzero p i s hs t)
    RingHom.ker ρ' = Ideal.span ({c (radial p i),c (nativeNearSlopeShift p i t)} : Set A) :=
  @mapped_kernel_pair (NativeChart p i)
    (DirectionPrincipalChart p i (nativeCoeff p i s)) k inferInstance inferInstance inferInstance
    (localizedDirectionCoefficient p i (nativeCoeff p i s)) (directionEval p i t)
    (localizedDirectionEval p i (nativeCoeff p i s) t
      (actual_direction_base_separator_nonzero p i s hs t))
    (radial p i) (nativeNearSlopeShift p i t)
    (actual_localized_direction_kernel p i (nativeCoeff p i s) t
      (actual_direction_base_separator_nonzero p i s hs t))
    (actual_native_near_direction_kernel_pair p i t)

end
end BiranII.NativeOriginalClusterNearKernelPair
