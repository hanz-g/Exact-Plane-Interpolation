import EPI.IncidenceRing

/-! The exact twenty-digit input. All 33 equations, including the partners, are checked by substitution in Lean. -/
namespace EPI.Incidence
noncomputable section
set_option autoImplicit false
open Finset Matrix

namespace Marked

/-- First eleven coefficients, then eleven representatives and
their partners, in the affine chart of the paper. -/
def seed (R : Type*) [CommRing R] : Point (Quad R) :=
  ![entry 14016873372896619683543 0,
    entry 1559265647005422737788 0,
    entry 12173225572976761895985 0,
    entry 6111677972354383826218 0,
    entry 1297823380224509515563 0,
    entry 829548092271443915590 0,
    entry 10035095612094653382965 0,
    entry 18361587469434296624781 0,
    entry 13589950526763204982870 0,
    entry 4314420890842824010217 0,
    entry 18865456833203914765411 0,
    entry 11624819221428803488636 4244421952305523695672,
    entry 15114497435259474760071 7259748724552703090094,
    entry 15114497435259474760071 11745215050328096348707,
    entry 11624819221428803488636 14760541822575275743129,
    entry 18017080845276760189384 9603154334403331015485,
    entry 6404636658755838754722 4645452896009421152959,
    entry 17430215446558557351904 9454414876200782006668,
    entry 13397720302752168903647 13779999148674656529481,
    entry 13397720302752168903647 5224964626206142909320,
    entry 6404636658755838754722 14359510878871378285842,
    entry 15831933089336952060561 15403775181429283113406,
    entry 4104979090408769180263 8757789647286477057796,
    entry 15221672837195281665548 2957275684947471629009,
    entry 15221672837195281665548 16047688089933327809792,
    entry 4104979090408769180263 10247174127594322381005,
    entry 17430215446558557351904 9550548898680017432133,
    entry 8007230325258442857743 8409118029968476412363,
    entry 18017080845276760189384 9401809440477468423316,
    entry 11402073625906831542951 18534740954873596425094,
    entry 11402073625906831542951 470222820007203013707,
    entry 8007230325258442857743 10595845744912323026438,
    entry 15831933089336952060561 3601188593451516325395]

theorem seed_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    change f ∘ seed R = seed S := by
  funext i
  fin_cases i <;> exact change_entry f _ _

def start : Point k :=
  ![entry 7 0,
    entry 4 0,
    entry 6 0,
    entry 3 0,
    entry 4 0,
    entry 12 0,
    entry 7 0,
    entry 10 0,
    entry 1 0,
    entry 7 0,
    entry 8 0,
    entry 5 4,
    entry 5 6,
    entry 5 7,
    entry 5 9,
    entry 0 2,
    entry 3 3,
    entry 0 6,
    entry 10 5,
    entry 10 8,
    entry 3 10,
    entry 10 6,
    entry 6 3,
    entry 2 8,
    entry 2 5,
    entry 6 10,
    entry 0 7,
    entry 8 5,
    entry 0 11,
    entry 3 5,
    entry 3 8,
    entry 8 8,
    entry 10 7]

set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

theorem seed13 : seed (ZMod 13) = start := by
  funext i
  fin_cases i <;> rfl

theorem seed_first : red ∘ seed ℤ_[13] = start :=
  (seed_map PadicInt.toZMod).trans seed13

theorem seed_high : high ∘ seed ℤ_[13] = seed (ZMod (13^20)) :=
  seed_map (PadicInt.toZModPow 20)

theorem residual : value system (seed (ZMod (13^20))) = 0 := by
  funext i
  fin_cases i <;> rfl

end Marked

end
end EPI.Incidence
