import EPI.SmallRank

/-! Ranks for the unweighted shifted test. For m = 43 and 49 the actual negative-twist test is proved in EPI.NegativeTwist. -/
namespace EPI.Sextic.Sample
open Matrix
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option synthInstance.maxHeartbeats 2000000
set_option synthInstance.maxSize 800
local instance : Fact (Nat.Prime 1021) := ⟨prime⟩

private def inv6 : Matrix (Fin 4) (Fin 4) F :=
  .of ![![164,627,424,804],
    ![687,695,855,610],
    ![299,447,783,833],
    ![599,1009,889,667]]

theorem rank6 : (shift 1 4).rank = 4 :=
  full _ (lower (shift 1 4) inv6 (by decide) (by decide) (by decide +kernel))

private def inv12 : Matrix (Fin 7) (Fin 7) F :=
  .of ![![636,462,655,698,452,462,369],
    ![352,566,499,334,808,337,1],
    ![607,407,220,78,370,796,281],
    ![522,107,983,797,665,300,534],
    ![356,119,978,44,38,2,412],
    ![586,12,468,751,811,981,110],
    ![219,737,358,780,243,726,442]]

theorem rank12 : (shift 2 7).rank = 7 :=
  full _ (lower (shift 2 7) inv12 (by decide) (by decide) (by decide +kernel))

private def inv18 : Matrix (Fin 9) (Fin 9) F :=
  .of ![![533,942,28,625,843,302,340,100,648],
    ![652,826,503,6,850,40,315,855,42],
    ![764,1000,644,180,24,155,849,532,627],
    ![174,761,549,837,791,777,350,780,911],
    ![1000,901,84,496,642,475,695,517,34],
    ![456,787,288,368,752,836,219,929,351],
    ![616,203,506,501,523,33,832,486,740],
    ![740,274,790,413,480,290,461,842,429],
    ![335,220,939,137,414,847,489,986,989]]

private def factors18 : Matrix (Fin 9) (Fin 10) F :=
  .of ![![1,0,0,0,0,0,0,0,0,901],
    ![0,1,0,0,0,0,0,0,0,794],
    ![0,0,1,0,0,0,0,0,0,576],
    ![0,0,0,1,0,0,0,0,0,763],
    ![0,0,0,0,1,0,0,0,0,780],
    ![0,0,0,0,0,1,0,0,0,29],
    ![0,0,0,0,0,0,1,0,0,731],
    ![0,0,0,0,0,0,0,1,0,870],
    ![0,0,0,0,0,0,0,0,1,943]]

theorem rank18 : (shift 3 10).rank = 9 :=
  le_antisymm (upper (shift 3 10) factors18 (by decide) (by decide +kernel))
    (lower (shift 3 10) inv18 (by decide) (by decide) (by decide +kernel))

private def inv24 : Matrix (Fin 10) (Fin 10) F :=
  .of ![![286,633,211,563,233,142,768,124,280,1010],
    ![278,278,804,368,65,872,1010,724,206,344],
    ![921,394,816,80,776,948,792,443,167,561],
    ![409,207,921,528,939,925,847,162,680,907],
    ![678,668,791,796,247,741,225,205,875,212],
    ![800,139,190,664,858,494,243,683,344,733],
    ![883,439,778,904,201,546,146,853,987,335],
    ![263,864,443,562,695,494,855,106,45,679],
    ![920,54,548,913,970,894,642,64,306,289],
    ![210,419,113,46,273,839,300,424,904,219]]

theorem rank24 : (shift 4 13).rank = 10 :=
  full _ (lower (shift 4 13) inv24 (by decide) (by decide) (by decide +kernel))

private def inv30 : Matrix (Fin 10) (Fin 10) F :=
  .of ![![299,226,838,624,249,544,265,163,408,631],
    ![881,161,492,947,662,436,500,86,639,570],
    ![984,613,645,283,505,947,29,230,818,257],
    ![563,843,543,524,210,534,924,963,101,643],
    ![228,748,541,761,608,604,933,133,816,272],
    ![44,38,370,1016,776,355,419,959,43,471],
    ![220,672,127,692,707,243,1012,96,421,71],
    ![265,902,506,74,686,469,567,140,577,710],
    ![783,889,304,15,262,272,10,780,32,953],
    ![120,564,487,403,415,868,166,801,432,415]]

theorem rank30 : (shift 5 16).rank = 10 :=
  full _ (lower (shift 5 16) inv30 (by decide) (by decide) (by decide +kernel))

private def inv43 : Matrix (Fin 3) (Fin 3) F :=
  .of ![![980,0,762],
    ![573,968,46],
    ![132,36,282]]

theorem rank43 : (shift 4 3).rank = 3 :=
  full _ (lower (shift 4 3) inv43 (by decide) (by decide) (by decide +kernel))

private def inv49 : Matrix (Fin 6) (Fin 6) F :=
  .of ![![362,981,327,151,910,530],
    ![162,109,353,287,133,416],
    ![926,121,269,140,417,801],
    ![528,452,326,399,98,1010],
    ![437,511,146,461,354,95],
    ![441,894,798,853,868,1013]]

theorem rank49 : (shift 5 6).rank = 6 :=
  full _ (lower (shift 5 6) inv49 (by decide) (by decide) (by decide +kernel))

end EPI.Sextic.Sample
