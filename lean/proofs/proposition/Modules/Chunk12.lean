import Blocks

private def segment60_0 : List ℕ := [162971, 162973, 162989, 162997, 163003, 163019, 163021, 163027, 163061, 163063, 163109, 163117, 163127, 163129, 163147, 163151, 163169]

private theorem segment60_0_eq : primesIn 162971 163171 = segment60_0 := by decide +kernel

private def segment60_1 : List ℕ := [163171, 163181, 163193, 163199, 163211, 163223, 163243, 163249, 163259, 163307, 163309, 163321, 163327, 163337, 163351, 163363, 163367]

private theorem segment60_1_eq : primesIn 163171 163371 = segment60_1 := by decide +kernel

private def segment60_2 : List ℕ := [163393, 163403, 163409, 163411, 163417, 163433, 163469, 163477, 163481, 163483, 163487, 163517, 163543, 163561, 163567]

private theorem segment60_2_eq : primesIn 163371 163571 = segment60_2 := by decide +kernel

private def segment60_3 : List ℕ := [163573, 163601, 163613, 163621, 163627, 163633, 163637, 163643, 163661, 163673, 163679, 163697, 163729, 163733, 163741, 163753]

private theorem segment60_3_eq : primesIn 163571 163771 = segment60_3 := by decide +kernel

private def segment60_4 : List ℕ := [163771, 163781, 163789, 163811, 163819, 163841, 163847, 163853, 163859, 163861, 163871, 163883, 163901, 163909, 163927]

private theorem segment60_4_eq : primesIn 163771 163971 = segment60_4 := by decide +kernel

private def segment60_5 : List ℕ := [163973, 163979, 163981, 163987, 163991, 163993, 163997, 164011, 164023, 164039, 164051, 164057, 164071, 164089, 164093, 164113, 164117, 164147, 164149]

private theorem segment60_5_eq : primesIn 163971 164171 = segment60_5 := by decide +kernel

private def segment60_6 : List ℕ := [164173, 164183, 164191, 164201, 164209, 164231, 164233, 164239, 164249, 164251, 164267, 164279, 164291, 164299, 164309, 164321, 164341, 164357, 164363]

private theorem segment60_6_eq : primesIn 164171 164371 = segment60_6 := by decide +kernel

private def segment60_7 : List ℕ := [164371, 164377, 164387, 164413, 164419, 164429, 164431, 164443, 164447, 164449, 164471, 164477, 164503, 164513, 164531, 164569]

private theorem segment60_7_eq : primesIn 164371 164571 = segment60_7 := by decide +kernel

private def segment60_8 : List ℕ := [164581, 164587, 164599, 164617, 164621, 164623, 164627, 164653, 164663, 164677, 164683, 164701, 164707, 164729, 164743, 164767]

private theorem segment60_8_eq : primesIn 164571 164771 = segment60_8 := by decide +kernel

private def segment60_9 : List ℕ := [164771, 164789, 164809, 164821, 164831, 164837, 164839, 164881, 164893, 164911, 164953, 164963]

private theorem segment60_9_eq : primesIn 164771 164971 = segment60_9 := by decide +kernel

private def segment60_10 : List ℕ := [164987, 164999, 165001, 165037, 165041, 165047, 165049, 165059, 165079, 165083, 165089, 165103, 165133, 165161]

private theorem segment60_10_eq : primesIn 164971 165171 = segment60_10 := by decide +kernel

private def segment60_11 : List ℕ := [165173, 165181, 165203, 165211, 165229, 165233, 165247, 165287, 165293, 165311, 165313, 165317, 165331, 165343, 165349, 165367]

private theorem segment60_11_eq : primesIn 165171 165371 = segment60_11 := by decide +kernel

private def segment60_12 : List ℕ := [165379, 165383, 165391, 165397, 165437, 165443, 165449, 165457, 165463, 165469, 165479, 165511, 165523, 165527, 165533, 165541, 165551, 165553, 165559, 165569]

private theorem segment60_12_eq : primesIn 165371 165571 = segment60_12 := by decide +kernel

private def segment60_13 : List ℕ := [165587, 165589, 165601, 165611, 165617, 165653, 165667, 165673, 165701, 165703, 165707, 165709, 165713, 165719, 165721, 165749]

private theorem segment60_13_eq : primesIn 165571 165771 = segment60_13 := by decide +kernel

private def segment60_14 : List ℕ := [165779]

private theorem segment60_14_eq : primesIn 165771 165799 = segment60_14 := by decide +kernel

private def primes60_14 : List ℕ := segment60_14

private theorem primes60_14_eq : primesIn 165771 165799 = primes60_14 :=
  segment60_14_eq

private def primes60_13 : List ℕ := segment60_13 ++ primes60_14

private theorem primes60_13_eq : primesIn 165571 165799 = primes60_13 := by
  unfold primes60_13
  exact primesIn_join_checked (a := 165571) (b := 165771) (c := 165799)
    (xs := segment60_13) (ys := primes60_14) (by decide) (by decide)
    segment60_13_eq primes60_14_eq

private def primes60_12 : List ℕ := segment60_12 ++ primes60_13

private theorem primes60_12_eq : primesIn 165371 165799 = primes60_12 := by
  unfold primes60_12
  exact primesIn_join_checked (a := 165371) (b := 165571) (c := 165799)
    (xs := segment60_12) (ys := primes60_13) (by decide) (by decide)
    segment60_12_eq primes60_13_eq

private def primes60_11 : List ℕ := segment60_11 ++ primes60_12

private theorem primes60_11_eq : primesIn 165171 165799 = primes60_11 := by
  unfold primes60_11
  exact primesIn_join_checked (a := 165171) (b := 165371) (c := 165799)
    (xs := segment60_11) (ys := primes60_12) (by decide) (by decide)
    segment60_11_eq primes60_12_eq

private def primes60_10 : List ℕ := segment60_10 ++ primes60_11

private theorem primes60_10_eq : primesIn 164971 165799 = primes60_10 := by
  unfold primes60_10
  exact primesIn_join_checked (a := 164971) (b := 165171) (c := 165799)
    (xs := segment60_10) (ys := primes60_11) (by decide) (by decide)
    segment60_10_eq primes60_11_eq

private def primes60_9 : List ℕ := segment60_9 ++ primes60_10

private theorem primes60_9_eq : primesIn 164771 165799 = primes60_9 := by
  unfold primes60_9
  exact primesIn_join_checked (a := 164771) (b := 164971) (c := 165799)
    (xs := segment60_9) (ys := primes60_10) (by decide) (by decide)
    segment60_9_eq primes60_10_eq

private def primes60_8 : List ℕ := segment60_8 ++ primes60_9

private theorem primes60_8_eq : primesIn 164571 165799 = primes60_8 := by
  unfold primes60_8
  exact primesIn_join_checked (a := 164571) (b := 164771) (c := 165799)
    (xs := segment60_8) (ys := primes60_9) (by decide) (by decide)
    segment60_8_eq primes60_9_eq

private def primes60_7 : List ℕ := segment60_7 ++ primes60_8

private theorem primes60_7_eq : primesIn 164371 165799 = primes60_7 := by
  unfold primes60_7
  exact primesIn_join_checked (a := 164371) (b := 164571) (c := 165799)
    (xs := segment60_7) (ys := primes60_8) (by decide) (by decide)
    segment60_7_eq primes60_8_eq

private def primes60_6 : List ℕ := segment60_6 ++ primes60_7

private theorem primes60_6_eq : primesIn 164171 165799 = primes60_6 := by
  unfold primes60_6
  exact primesIn_join_checked (a := 164171) (b := 164371) (c := 165799)
    (xs := segment60_6) (ys := primes60_7) (by decide) (by decide)
    segment60_6_eq primes60_7_eq

private def primes60_5 : List ℕ := segment60_5 ++ primes60_6

private theorem primes60_5_eq : primesIn 163971 165799 = primes60_5 := by
  unfold primes60_5
  exact primesIn_join_checked (a := 163971) (b := 164171) (c := 165799)
    (xs := segment60_5) (ys := primes60_6) (by decide) (by decide)
    segment60_5_eq primes60_6_eq

private def primes60_4 : List ℕ := segment60_4 ++ primes60_5

private theorem primes60_4_eq : primesIn 163771 165799 = primes60_4 := by
  unfold primes60_4
  exact primesIn_join_checked (a := 163771) (b := 163971) (c := 165799)
    (xs := segment60_4) (ys := primes60_5) (by decide) (by decide)
    segment60_4_eq primes60_5_eq

private def primes60_3 : List ℕ := segment60_3 ++ primes60_4

private theorem primes60_3_eq : primesIn 163571 165799 = primes60_3 := by
  unfold primes60_3
  exact primesIn_join_checked (a := 163571) (b := 163771) (c := 165799)
    (xs := segment60_3) (ys := primes60_4) (by decide) (by decide)
    segment60_3_eq primes60_4_eq

private def primes60_2 : List ℕ := segment60_2 ++ primes60_3

private theorem primes60_2_eq : primesIn 163371 165799 = primes60_2 := by
  unfold primes60_2
  exact primesIn_join_checked (a := 163371) (b := 163571) (c := 165799)
    (xs := segment60_2) (ys := primes60_3) (by decide) (by decide)
    segment60_2_eq primes60_3_eq

private def primes60_1 : List ℕ := segment60_1 ++ primes60_2

private theorem primes60_1_eq : primesIn 163171 165799 = primes60_1 := by
  unfold primes60_1
  exact primesIn_join_checked (a := 163171) (b := 163371) (c := 165799)
    (xs := segment60_1) (ys := primes60_2) (by decide) (by decide)
    segment60_1_eq primes60_2_eq

private def primes60_0 : List ℕ := segment60_0 ++ primes60_1

private theorem primes60_0_eq : primesIn 162971 165799 = primes60_0 := by
  unfold primes60_0
  exact primesIn_join_checked (a := 162971) (b := 163171) (c := 165799)
    (xs := segment60_0) (ys := primes60_1) (by decide) (by decide)
    segment60_0_eq primes60_1_eq

private def lengths60 : List ℕ := [2, 3, 3, 2, 4, 2, 3, 2, 1, 1, 3, 2, 3, 1, 2, 5, 1, 5, 1, 1, 3, 1, 6, 1, 2, 1, 3, 1, 3, 2, 6, 1, 2, 1, 7, 1, 1, 1, 2, 1, 2, 2, 2, 5, 5, 1, 1, 3, 1, 1, 5, 4, 3, 2, 2, 1, 1, 2, 1, 4, 2, 2, 2, 1, 1, 2, 1, 1, 4, 1, 1, 1, 2, 1, 2, 5, 3, 1, 1, 1, 2, 2, 2, 1, 2, 3, 1, 2, 1, 4, 7, 1, 8, 2, 3, 1, 2, 7, 1, 1]

theorem clusterBlock60 :
    VerifiedClusterBlock ⟨5800, 162971, some 162947⟩ ⟨5900, 165799, some 165779⟩ := by
  refine ⟨primes60_0, lengths60, primes60_0_eq, ?_, by decide +kernel⟩
  exact (encodedLengths_eq 5800 100 (by decide) (by decide +kernel)).trans (by decide +kernel)

private def segment61_0 : List ℕ := [165799, 165811, 165817, 165829, 165833, 165857, 165877, 165883, 165887, 165901, 165931, 165941, 165947, 165961, 165983]

private theorem segment61_0_eq : primesIn 165799 165999 = segment61_0 := by decide +kernel

private def segment61_1 : List ℕ := [166013, 166021, 166027, 166031, 166043, 166063, 166081, 166099, 166147, 166151, 166157, 166169, 166183, 166189]

private theorem segment61_1_eq : primesIn 165999 166199 = segment61_1 := by decide +kernel

private def segment61_2 : List ℕ := [166207, 166219, 166237, 166247, 166259, 166273, 166289, 166297, 166301, 166303, 166319, 166349, 166351, 166357, 166363, 166393]

private theorem segment61_2_eq : primesIn 166199 166399 = segment61_2 := by decide +kernel

private def segment61_3 : List ℕ := [166399, 166403, 166409, 166417, 166429, 166457, 166471, 166487, 166541, 166561, 166567, 166571, 166597]

private theorem segment61_3_eq : primesIn 166399 166599 = segment61_3 := by decide +kernel

private def segment61_4 : List ℕ := [166601, 166603, 166609, 166613, 166619, 166627, 166631, 166643, 166657, 166667, 166669, 166679, 166693, 166703, 166723, 166739, 166741, 166781, 166783]

private theorem segment61_4_eq : primesIn 166599 166799 = segment61_4 := by decide +kernel

private def segment61_5 : List ℕ := [166799, 166807, 166823, 166841, 166843, 166847, 166849, 166853, 166861, 166867, 166871, 166909, 166919, 166931, 166949, 166967, 166973, 166979, 166987]

private theorem segment61_5_eq : primesIn 166799 166999 = segment61_5 := by decide +kernel

private def segment61_6 : List ℕ := [167009, 167017, 167021, 167023, 167033, 167039, 167047, 167051, 167071, 167077, 167081, 167087, 167099, 167107, 167113, 167117, 167119, 167149, 167159, 167173, 167177, 167191, 167197]

private theorem segment61_6_eq : primesIn 166999 167199 = segment61_6 := by decide +kernel

private def segment61_7 : List ℕ := [167213, 167221, 167249, 167261, 167267, 167269, 167309, 167311, 167317, 167329, 167339, 167341, 167381, 167393]

private theorem segment61_7_eq : primesIn 167199 167399 = segment61_7 := by decide +kernel

private def segment61_8 : List ℕ := [167407, 167413, 167423, 167429, 167437, 167441, 167443, 167449, 167471, 167483, 167491, 167521, 167537, 167543, 167593, 167597]

private theorem segment61_8_eq : primesIn 167399 167599 = segment61_8 := by decide +kernel

private def segment61_9 : List ℕ := [167611, 167621, 167623, 167627, 167633, 167641, 167663, 167677, 167683, 167711, 167729, 167747, 167759, 167771, 167777, 167779]

private theorem segment61_9_eq : primesIn 167599 167799 = segment61_9 := by decide +kernel

private def segment61_10 : List ℕ := [167801, 167809, 167861, 167863, 167873, 167879, 167887, 167891, 167899, 167911, 167917, 167953, 167971, 167987]

private theorem segment61_10_eq : primesIn 167799 167999 = segment61_10 := by decide +kernel

private def segment61_11 : List ℕ := [168013, 168023, 168029, 168037, 168043, 168067, 168071, 168083, 168089, 168109, 168127, 168143, 168151, 168193, 168197]

private theorem segment61_11_eq : primesIn 167999 168199 = segment61_11 := by decide +kernel

private def segment61_12 : List ℕ := [168211, 168227, 168247, 168253, 168263, 168269, 168277, 168281, 168293, 168323, 168331, 168347, 168353, 168391]

private theorem segment61_12_eq : primesIn 168199 168399 = segment61_12 := by decide +kernel

private def segment61_13 : List ℕ := [168409, 168433, 168449, 168451, 168457, 168463, 168481, 168491, 168499, 168523, 168527, 168533, 168541, 168559]

private theorem segment61_13_eq : primesIn 168399 168599 = segment61_13 := by decide +kernel

private def segment61_14 : List ℕ := [168599, 168601]

private theorem segment61_14_eq : primesIn 168599 168617 = segment61_14 := by decide +kernel

private def primes61_14 : List ℕ := segment61_14

private theorem primes61_14_eq : primesIn 168599 168617 = primes61_14 :=
  segment61_14_eq

private def primes61_13 : List ℕ := segment61_13 ++ primes61_14

private theorem primes61_13_eq : primesIn 168399 168617 = primes61_13 := by
  unfold primes61_13
  exact primesIn_join_checked (a := 168399) (b := 168599) (c := 168617)
    (xs := segment61_13) (ys := primes61_14) (by decide) (by decide)
    segment61_13_eq primes61_14_eq

private def primes61_12 : List ℕ := segment61_12 ++ primes61_13

private theorem primes61_12_eq : primesIn 168199 168617 = primes61_12 := by
  unfold primes61_12
  exact primesIn_join_checked (a := 168199) (b := 168399) (c := 168617)
    (xs := segment61_12) (ys := primes61_13) (by decide) (by decide)
    segment61_12_eq primes61_13_eq

private def primes61_11 : List ℕ := segment61_11 ++ primes61_12

private theorem primes61_11_eq : primesIn 167999 168617 = primes61_11 := by
  unfold primes61_11
  exact primesIn_join_checked (a := 167999) (b := 168199) (c := 168617)
    (xs := segment61_11) (ys := primes61_12) (by decide) (by decide)
    segment61_11_eq primes61_12_eq

private def primes61_10 : List ℕ := segment61_10 ++ primes61_11

private theorem primes61_10_eq : primesIn 167799 168617 = primes61_10 := by
  unfold primes61_10
  exact primesIn_join_checked (a := 167799) (b := 167999) (c := 168617)
    (xs := segment61_10) (ys := primes61_11) (by decide) (by decide)
    segment61_10_eq primes61_11_eq

private def primes61_9 : List ℕ := segment61_9 ++ primes61_10

private theorem primes61_9_eq : primesIn 167599 168617 = primes61_9 := by
  unfold primes61_9
  exact primesIn_join_checked (a := 167599) (b := 167799) (c := 168617)
    (xs := segment61_9) (ys := primes61_10) (by decide) (by decide)
    segment61_9_eq primes61_10_eq

private def primes61_8 : List ℕ := segment61_8 ++ primes61_9

private theorem primes61_8_eq : primesIn 167399 168617 = primes61_8 := by
  unfold primes61_8
  exact primesIn_join_checked (a := 167399) (b := 167599) (c := 168617)
    (xs := segment61_8) (ys := primes61_9) (by decide) (by decide)
    segment61_8_eq primes61_9_eq

private def primes61_7 : List ℕ := segment61_7 ++ primes61_8

private theorem primes61_7_eq : primesIn 167199 168617 = primes61_7 := by
  unfold primes61_7
  exact primesIn_join_checked (a := 167199) (b := 167399) (c := 168617)
    (xs := segment61_7) (ys := primes61_8) (by decide) (by decide)
    segment61_7_eq primes61_8_eq

private def primes61_6 : List ℕ := segment61_6 ++ primes61_7

private theorem primes61_6_eq : primesIn 166999 168617 = primes61_6 := by
  unfold primes61_6
  exact primesIn_join_checked (a := 166999) (b := 167199) (c := 168617)
    (xs := segment61_6) (ys := primes61_7) (by decide) (by decide)
    segment61_6_eq primes61_7_eq

private def primes61_5 : List ℕ := segment61_5 ++ primes61_6

private theorem primes61_5_eq : primesIn 166799 168617 = primes61_5 := by
  unfold primes61_5
  exact primesIn_join_checked (a := 166799) (b := 166999) (c := 168617)
    (xs := segment61_5) (ys := primes61_6) (by decide) (by decide)
    segment61_5_eq primes61_6_eq

private def primes61_4 : List ℕ := segment61_4 ++ primes61_5

private theorem primes61_4_eq : primesIn 166599 168617 = primes61_4 := by
  unfold primes61_4
  exact primesIn_join_checked (a := 166599) (b := 166799) (c := 168617)
    (xs := segment61_4) (ys := primes61_5) (by decide) (by decide)
    segment61_4_eq primes61_5_eq

private def primes61_3 : List ℕ := segment61_3 ++ primes61_4

private theorem primes61_3_eq : primesIn 166399 168617 = primes61_3 := by
  unfold primes61_3
  exact primesIn_join_checked (a := 166399) (b := 166599) (c := 168617)
    (xs := segment61_3) (ys := primes61_4) (by decide) (by decide)
    segment61_3_eq primes61_4_eq

private def primes61_2 : List ℕ := segment61_2 ++ primes61_3

private theorem primes61_2_eq : primesIn 166199 168617 = primes61_2 := by
  unfold primes61_2
  exact primesIn_join_checked (a := 166199) (b := 166399) (c := 168617)
    (xs := segment61_2) (ys := primes61_3) (by decide) (by decide)
    segment61_2_eq primes61_3_eq

private def primes61_1 : List ℕ := segment61_1 ++ primes61_2

private theorem primes61_1_eq : primesIn 165999 168617 = primes61_1 := by
  unfold primes61_1
  exact primesIn_join_checked (a := 165999) (b := 166199) (c := 168617)
    (xs := segment61_1) (ys := primes61_2) (by decide) (by decide)
    segment61_1_eq primes61_2_eq

private def primes61_0 : List ℕ := segment61_0 ++ primes61_1

private theorem primes61_0_eq : primesIn 165799 168617 = primes61_0 := by
  unfold primes61_0
  exact primesIn_join_checked (a := 165799) (b := 165999) (c := 168617)
    (xs := segment61_0) (ys := primes61_1) (by decide) (by decide)
    segment61_0_eq primes61_1_eq

private def lengths61 : List ℕ := [1, 2, 2, 1, 3, 1, 3, 1, 1, 4, 1, 1, 1, 1, 3, 1, 2, 1, 1, 2, 1, 1, 4, 1, 4, 5, 1, 1, 1, 1, 1, 3, 8, 1, 4, 2, 1, 2, 2, 2, 1, 8, 2, 1, 1, 4, 8, 4, 5, 2, 2, 2, 2, 1, 3, 3, 3, 1, 1, 8, 1, 2, 1, 2, 2, 6, 1, 2, 1, 1, 1, 1, 3, 2, 7, 2, 1, 1, 1, 5, 2, 2, 1, 1, 2, 2, 1, 1, 6, 1, 2, 2, 1, 1, 1, 4, 3, 4, 1, 2]

theorem clusterBlock61 :
    VerifiedClusterBlock ⟨5900, 165799, some 165779⟩ ⟨6000, 168617, some 168601⟩ := by
  refine ⟨primes61_0, lengths61, primes61_0_eq, ?_, by decide +kernel⟩
  exact (encodedLengths_eq 5900 100 (by decide) (by decide +kernel)).trans (by decide +kernel)

private def segment62_0 : List ℕ := [168617, 168629, 168631, 168643, 168673, 168677, 168697, 168713, 168719, 168731, 168737, 168743, 168761, 168769, 168781, 168803]

private theorem segment62_0_eq : primesIn 168617 168817 = segment62_0 := by decide +kernel

private def segment62_1 : List ℕ := [168851, 168863, 168869, 168887, 168893, 168899, 168901, 168913, 168937, 168943, 168977, 168991, 169003, 169007, 169009]

private theorem segment62_1_eq : primesIn 168817 169017 = segment62_1 := by decide +kernel

private def segment62_2 : List ℕ := [169019, 169049, 169063, 169067, 169069, 169079, 169093, 169097, 169111, 169129, 169151, 169159, 169177, 169181, 169199]

private theorem segment62_2_eq : primesIn 169017 169217 = segment62_2 := by decide +kernel

private def segment62_3 : List ℕ := [169217, 169219, 169241, 169243, 169249, 169259, 169283, 169307, 169313, 169319, 169321, 169327, 169339, 169343, 169361, 169369, 169373, 169399, 169409]

private theorem segment62_3_eq : primesIn 169217 169417 = segment62_3 := by decide +kernel

private def segment62_4 : List ℕ := [169427, 169457, 169471, 169483, 169489, 169493, 169501, 169523, 169531, 169553, 169567, 169583, 169591, 169607]

private theorem segment62_4_eq : primesIn 169417 169617 = segment62_4 := by decide +kernel

private def segment62_5 : List ℕ := [169627, 169633, 169639, 169649, 169657, 169661, 169667, 169681, 169691, 169693, 169709, 169733, 169751, 169753, 169769, 169777, 169783, 169789]

private theorem segment62_5_eq : primesIn 169617 169817 = segment62_5 := by decide +kernel

private def segment62_6 : List ℕ := [169817, 169823, 169831, 169837, 169843, 169859, 169889, 169891, 169909, 169913, 169919, 169933, 169937, 169943, 169951, 169957, 169987, 169991, 170003]

private theorem segment62_6_eq : primesIn 169817 170017 = segment62_6 := by decide +kernel

private def segment62_7 : List ℕ := [170021, 170029, 170047, 170057, 170063, 170081, 170099, 170101, 170111, 170123, 170141, 170167, 170179, 170189, 170197, 170207, 170213]

private theorem segment62_7_eq : primesIn 170017 170217 = segment62_7 := by decide +kernel

private def segment62_8 : List ℕ := [170227, 170231, 170239, 170243, 170249, 170263, 170267, 170279, 170293, 170299, 170327, 170341, 170347, 170351, 170353, 170363, 170369, 170371, 170383, 170389, 170393, 170413]

private theorem segment62_8_eq : primesIn 170217 170417 = segment62_8 := by decide +kernel

private def segment62_9 : List ℕ := [170441, 170447, 170473, 170483, 170497, 170503, 170509, 170537, 170539, 170551, 170557, 170579, 170603, 170609]

private theorem segment62_9_eq : primesIn 170417 170617 = segment62_9 := by decide +kernel

private def segment62_10 : List ℕ := [170627, 170633, 170641, 170647, 170669, 170689, 170701, 170707, 170711, 170741, 170749, 170759, 170761, 170767, 170773, 170777, 170801, 170809, 170813]

private theorem segment62_10_eq : primesIn 170617 170817 = segment62_10 := by decide +kernel

private def segment62_11 : List ℕ := [170827, 170837, 170843, 170851, 170857, 170873, 170881, 170887, 170899, 170921, 170927, 170953, 170957, 170971, 171007]

private theorem segment62_11_eq : primesIn 170817 171017 = segment62_11 := by decide +kernel

private def segment62_12 : List ℕ := [171023, 171029, 171043, 171047, 171049, 171053, 171077, 171079, 171091, 171103, 171131, 171161, 171163, 171167, 171169, 171179, 171203]

private theorem segment62_12_eq : primesIn 171017 171217 = segment62_12 := by decide +kernel

private def segment62_13 : List ℕ := [171233]

private theorem segment62_13_eq : primesIn 171217 171251 = segment62_13 := by decide +kernel

private def primes62_13 : List ℕ := segment62_13

private theorem primes62_13_eq : primesIn 171217 171251 = primes62_13 :=
  segment62_13_eq

private def primes62_12 : List ℕ := segment62_12 ++ primes62_13

private theorem primes62_12_eq : primesIn 171017 171251 = primes62_12 := by
  unfold primes62_12
  exact primesIn_join_checked (a := 171017) (b := 171217) (c := 171251)
    (xs := segment62_12) (ys := primes62_13) (by decide) (by decide)
    segment62_12_eq primes62_13_eq

private def primes62_11 : List ℕ := segment62_11 ++ primes62_12

private theorem primes62_11_eq : primesIn 170817 171251 = primes62_11 := by
  unfold primes62_11
  exact primesIn_join_checked (a := 170817) (b := 171017) (c := 171251)
    (xs := segment62_11) (ys := primes62_12) (by decide) (by decide)
    segment62_11_eq primes62_12_eq

private def primes62_10 : List ℕ := segment62_10 ++ primes62_11

private theorem primes62_10_eq : primesIn 170617 171251 = primes62_10 := by
  unfold primes62_10
  exact primesIn_join_checked (a := 170617) (b := 170817) (c := 171251)
    (xs := segment62_10) (ys := primes62_11) (by decide) (by decide)
    segment62_10_eq primes62_11_eq

private def primes62_9 : List ℕ := segment62_9 ++ primes62_10

private theorem primes62_9_eq : primesIn 170417 171251 = primes62_9 := by
  unfold primes62_9
  exact primesIn_join_checked (a := 170417) (b := 170617) (c := 171251)
    (xs := segment62_9) (ys := primes62_10) (by decide) (by decide)
    segment62_9_eq primes62_10_eq

private def primes62_8 : List ℕ := segment62_8 ++ primes62_9

private theorem primes62_8_eq : primesIn 170217 171251 = primes62_8 := by
  unfold primes62_8
  exact primesIn_join_checked (a := 170217) (b := 170417) (c := 171251)
    (xs := segment62_8) (ys := primes62_9) (by decide) (by decide)
    segment62_8_eq primes62_9_eq

private def primes62_7 : List ℕ := segment62_7 ++ primes62_8

private theorem primes62_7_eq : primesIn 170017 171251 = primes62_7 := by
  unfold primes62_7
  exact primesIn_join_checked (a := 170017) (b := 170217) (c := 171251)
    (xs := segment62_7) (ys := primes62_8) (by decide) (by decide)
    segment62_7_eq primes62_8_eq

private def primes62_6 : List ℕ := segment62_6 ++ primes62_7

private theorem primes62_6_eq : primesIn 169817 171251 = primes62_6 := by
  unfold primes62_6
  exact primesIn_join_checked (a := 169817) (b := 170017) (c := 171251)
    (xs := segment62_6) (ys := primes62_7) (by decide) (by decide)
    segment62_6_eq primes62_7_eq

private def primes62_5 : List ℕ := segment62_5 ++ primes62_6

private theorem primes62_5_eq : primesIn 169617 171251 = primes62_5 := by
  unfold primes62_5
  exact primesIn_join_checked (a := 169617) (b := 169817) (c := 171251)
    (xs := segment62_5) (ys := primes62_6) (by decide) (by decide)
    segment62_5_eq primes62_6_eq

private def primes62_4 : List ℕ := segment62_4 ++ primes62_5

private theorem primes62_4_eq : primesIn 169417 171251 = primes62_4 := by
  unfold primes62_4
  exact primesIn_join_checked (a := 169417) (b := 169617) (c := 171251)
    (xs := segment62_4) (ys := primes62_5) (by decide) (by decide)
    segment62_4_eq primes62_5_eq

private def primes62_3 : List ℕ := segment62_3 ++ primes62_4

private theorem primes62_3_eq : primesIn 169217 171251 = primes62_3 := by
  unfold primes62_3
  exact primesIn_join_checked (a := 169217) (b := 169417) (c := 171251)
    (xs := segment62_3) (ys := primes62_4) (by decide) (by decide)
    segment62_3_eq primes62_4_eq

private def primes62_2 : List ℕ := segment62_2 ++ primes62_3

private theorem primes62_2_eq : primesIn 169017 171251 = primes62_2 := by
  unfold primes62_2
  exact primesIn_join_checked (a := 169017) (b := 169217) (c := 171251)
    (xs := segment62_2) (ys := primes62_3) (by decide) (by decide)
    segment62_2_eq primes62_3_eq

private def primes62_1 : List ℕ := segment62_1 ++ primes62_2

private theorem primes62_1_eq : primesIn 168817 171251 = primes62_1 := by
  unfold primes62_1
  exact primesIn_join_checked (a := 168817) (b := 169017) (c := 171251)
    (xs := segment62_1) (ys := primes62_2) (by decide) (by decide)
    segment62_1_eq primes62_2_eq

private def primes62_0 : List ℕ := segment62_0 ++ primes62_1

private theorem primes62_0_eq : primesIn 168617 171251 = primes62_0 := by
  unfold primes62_0
  exact primesIn_join_checked (a := 168617) (b := 168817) (c := 171251)
    (xs := segment62_0) (ys := primes62_1) (by decide) (by decide)
    segment62_0_eq primes62_1_eq

private def lengths62 : List ℕ := [1, 2, 1, 2, 1, 2, 3, 2, 1, 1, 1, 2, 4, 1, 2, 1, 1, 4, 1, 4, 2, 1, 1, 2, 2, 1, 2, 4, 1, 5, 2, 3, 2, 1, 1, 1, 4, 2, 1, 1, 2, 1, 7, 3, 1, 1, 2, 4, 5, 1, 2, 3, 5, 2, 1, 2, 3, 1, 3, 1, 1, 1, 5, 5, 2, 1, 2, 1, 7, 3, 1, 2, 2, 3, 2, 2, 1, 2, 4, 1, 1, 3, 7, 3, 5, 3, 1, 2, 2, 1, 1, 2, 4, 2, 1, 1, 1, 5, 1, 1]

theorem clusterBlock62 :
    VerifiedClusterBlock ⟨6000, 168617, some 168601⟩ ⟨6100, 171251, some 171233⟩ := by
  refine ⟨primes62_0, lengths62, primes62_0_eq, ?_, by decide +kernel⟩
  exact (encodedLengths_eq 6000 100 (by decide) (by decide +kernel)).trans (by decide +kernel)

private def segment63_0 : List ℕ := [171251, 171253, 171263, 171271, 171293, 171299, 171317, 171329, 171341, 171383, 171401, 171403, 171427, 171439, 171449]

private theorem segment63_0_eq : primesIn 171251 171451 = segment63_0 := by decide +kernel

private def segment63_1 : List ℕ := [171467, 171469, 171473, 171481, 171491, 171517, 171529, 171539, 171541, 171553, 171559, 171571, 171583, 171617, 171629, 171637, 171641]

private theorem segment63_1_eq : primesIn 171451 171651 = segment63_1 := by decide +kernel

private def segment63_2 : List ℕ := [171653, 171659, 171671, 171673, 171679, 171697, 171707, 171713, 171719, 171733, 171757, 171761, 171763, 171793, 171799, 171803, 171811, 171823, 171827]

private theorem segment63_2_eq : primesIn 171651 171851 = segment63_2 := by decide +kernel

private def segment63_3 : List ℕ := [171851, 171863, 171869, 171877, 171881, 171889, 171917, 171923, 171929, 171937, 171947, 172001, 172009, 172021, 172027, 172031, 172049]

private theorem segment63_3_eq : primesIn 171851 172051 = segment63_3 := by decide +kernel

private def segment63_4 : List ℕ := [172069, 172079, 172093, 172097, 172127, 172147, 172153, 172157, 172169, 172171, 172181, 172199, 172213, 172217, 172219, 172223, 172243]

private theorem segment63_4_eq : primesIn 172051 172251 = segment63_4 := by decide +kernel

private def segment63_5 : List ℕ := [172259, 172279, 172283, 172297, 172307, 172313, 172321, 172331, 172343, 172351, 172357, 172373, 172399, 172411, 172421, 172423, 172427, 172433, 172439, 172441]

private theorem segment63_5_eq : primesIn 172251 172451 = segment63_5 := by decide +kernel

private def segment63_6 : List ℕ := [172489, 172507, 172517, 172519, 172541, 172553, 172561, 172573, 172583, 172589, 172597, 172603, 172607, 172619, 172633, 172643, 172649]

private theorem segment63_6_eq : primesIn 172451 172651 = segment63_6 := by decide +kernel

private def segment63_7 : List ℕ := [172657, 172663, 172673, 172681, 172687, 172709, 172717, 172721, 172741, 172751, 172759, 172787, 172801, 172807, 172829, 172849]

private theorem segment63_7_eq : primesIn 172651 172851 = segment63_7 := by decide +kernel

private def segment63_8 : List ℕ := [172853, 172859, 172867, 172871, 172877, 172883, 172933, 172969, 172973, 172981, 172987, 172993, 172999, 173021, 173023, 173039]

private theorem segment63_8_eq : primesIn 172851 173051 = segment63_8 := by decide +kernel

private def segment63_9 : List ℕ := [173053, 173059, 173081, 173087, 173099, 173137, 173141, 173149, 173177, 173183, 173189, 173191, 173207, 173209, 173219, 173249]

private theorem segment63_9_eq : primesIn 173051 173251 = segment63_9 := by decide +kernel

private def segment63_10 : List ℕ := [173263, 173267, 173273, 173291, 173293, 173297, 173309, 173347, 173357, 173359, 173429, 173431]

private theorem segment63_10_eq : primesIn 173251 173451 = segment63_10 := by decide +kernel

private def segment63_11 : List ℕ := [173473, 173483, 173491, 173497, 173501, 173531, 173539, 173543, 173549, 173561, 173573, 173599, 173617, 173629, 173647]

private theorem segment63_11_eq : primesIn 173451 173651 = segment63_11 := by decide +kernel

private def segment63_12 : List ℕ := [173651, 173659, 173669, 173671, 173683, 173687, 173699, 173707, 173713, 173729, 173741, 173743, 173773, 173777, 173779, 173783, 173807, 173819, 173827, 173839]

private theorem segment63_12_eq : primesIn 173651 173851 = segment63_12 := by decide +kernel

private def segment63_13 : List ℕ := [173851, 173861, 173867, 173891, 173897, 173909, 173917, 173923, 173933, 173969, 173977, 173981, 173993, 174007, 174017, 174019, 174047, 174049]

private theorem segment63_13_eq : primesIn 173851 174051 = segment63_13 := by decide +kernel

private def segment63_14 : List ℕ := [174061, 174067, 174071, 174077, 174079, 174091, 174101, 174121]

private theorem segment63_14_eq : primesIn 174051 174137 = segment63_14 := by decide +kernel

private def primes63_14 : List ℕ := segment63_14

private theorem primes63_14_eq : primesIn 174051 174137 = primes63_14 :=
  segment63_14_eq

private def primes63_13 : List ℕ := segment63_13 ++ primes63_14

private theorem primes63_13_eq : primesIn 173851 174137 = primes63_13 := by
  unfold primes63_13
  exact primesIn_join_checked (a := 173851) (b := 174051) (c := 174137)
    (xs := segment63_13) (ys := primes63_14) (by decide) (by decide)
    segment63_13_eq primes63_14_eq

private def primes63_12 : List ℕ := segment63_12 ++ primes63_13

private theorem primes63_12_eq : primesIn 173651 174137 = primes63_12 := by
  unfold primes63_12
  exact primesIn_join_checked (a := 173651) (b := 173851) (c := 174137)
    (xs := segment63_12) (ys := primes63_13) (by decide) (by decide)
    segment63_12_eq primes63_13_eq

private def primes63_11 : List ℕ := segment63_11 ++ primes63_12

private theorem primes63_11_eq : primesIn 173451 174137 = primes63_11 := by
  unfold primes63_11
  exact primesIn_join_checked (a := 173451) (b := 173651) (c := 174137)
    (xs := segment63_11) (ys := primes63_12) (by decide) (by decide)
    segment63_11_eq primes63_12_eq

private def primes63_10 : List ℕ := segment63_10 ++ primes63_11

private theorem primes63_10_eq : primesIn 173251 174137 = primes63_10 := by
  unfold primes63_10
  exact primesIn_join_checked (a := 173251) (b := 173451) (c := 174137)
    (xs := segment63_10) (ys := primes63_11) (by decide) (by decide)
    segment63_10_eq primes63_11_eq

private def primes63_9 : List ℕ := segment63_9 ++ primes63_10

private theorem primes63_9_eq : primesIn 173051 174137 = primes63_9 := by
  unfold primes63_9
  exact primesIn_join_checked (a := 173051) (b := 173251) (c := 174137)
    (xs := segment63_9) (ys := primes63_10) (by decide) (by decide)
    segment63_9_eq primes63_10_eq

private def primes63_8 : List ℕ := segment63_8 ++ primes63_9

private theorem primes63_8_eq : primesIn 172851 174137 = primes63_8 := by
  unfold primes63_8
  exact primesIn_join_checked (a := 172851) (b := 173051) (c := 174137)
    (xs := segment63_8) (ys := primes63_9) (by decide) (by decide)
    segment63_8_eq primes63_9_eq

private def primes63_7 : List ℕ := segment63_7 ++ primes63_8

private theorem primes63_7_eq : primesIn 172651 174137 = primes63_7 := by
  unfold primes63_7
  exact primesIn_join_checked (a := 172651) (b := 172851) (c := 174137)
    (xs := segment63_7) (ys := primes63_8) (by decide) (by decide)
    segment63_7_eq primes63_8_eq

private def primes63_6 : List ℕ := segment63_6 ++ primes63_7

private theorem primes63_6_eq : primesIn 172451 174137 = primes63_6 := by
  unfold primes63_6
  exact primesIn_join_checked (a := 172451) (b := 172651) (c := 174137)
    (xs := segment63_6) (ys := primes63_7) (by decide) (by decide)
    segment63_6_eq primes63_7_eq

private def primes63_5 : List ℕ := segment63_5 ++ primes63_6

private theorem primes63_5_eq : primesIn 172251 174137 = primes63_5 := by
  unfold primes63_5
  exact primesIn_join_checked (a := 172251) (b := 172451) (c := 174137)
    (xs := segment63_5) (ys := primes63_6) (by decide) (by decide)
    segment63_5_eq primes63_6_eq

private def primes63_4 : List ℕ := segment63_4 ++ primes63_5

private theorem primes63_4_eq : primesIn 172051 174137 = primes63_4 := by
  unfold primes63_4
  exact primesIn_join_checked (a := 172051) (b := 172251) (c := 174137)
    (xs := segment63_4) (ys := primes63_5) (by decide) (by decide)
    segment63_4_eq primes63_5_eq

private def primes63_3 : List ℕ := segment63_3 ++ primes63_4

private theorem primes63_3_eq : primesIn 171851 174137 = primes63_3 := by
  unfold primes63_3
  exact primesIn_join_checked (a := 171851) (b := 172051) (c := 174137)
    (xs := segment63_3) (ys := primes63_4) (by decide) (by decide)
    segment63_3_eq primes63_4_eq

private def primes63_2 : List ℕ := segment63_2 ++ primes63_3

private theorem primes63_2_eq : primesIn 171651 174137 = primes63_2 := by
  unfold primes63_2
  exact primesIn_join_checked (a := 171651) (b := 171851) (c := 174137)
    (xs := segment63_2) (ys := primes63_3) (by decide) (by decide)
    segment63_2_eq primes63_3_eq

private def primes63_1 : List ℕ := segment63_1 ++ primes63_2

private theorem primes63_1_eq : primesIn 171451 174137 = primes63_1 := by
  unfold primes63_1
  exact primesIn_join_checked (a := 171451) (b := 171651) (c := 174137)
    (xs := segment63_1) (ys := primes63_2) (by decide) (by decide)
    segment63_1_eq primes63_2_eq

private def primes63_0 : List ℕ := segment63_0 ++ primes63_1

private theorem primes63_0_eq : primesIn 171251 174137 = primes63_0 := by
  unfold primes63_0
  exact primesIn_join_checked (a := 171251) (b := 171451) (c := 174137)
    (xs := segment63_0) (ys := primes63_1) (by decide) (by decide)
    segment63_0_eq primes63_1_eq

private def lengths63 : List ℕ := [4, 2, 1, 1, 1, 1, 2, 1, 2, 5, 1, 3, 2, 1, 1, 1, 3, 2, 3, 4, 1, 3, 4, 2, 1, 5, 5, 2, 3, 1, 2, 2, 1, 3, 3, 1, 4, 1, 1, 2, 5, 3, 1, 1, 7, 1, 3, 1, 2, 6, 1, 8, 3, 3, 1, 2, 1, 7, 1, 6, 2, 1, 2, 2, 1, 3, 4, 3, 1, 3, 3, 1, 3, 2, 5, 4, 1, 1, 1, 1, 1, 5, 2, 3, 1, 2, 4, 1, 2, 1, 3, 2, 4, 3, 1, 3, 2, 5, 2, 1]

theorem clusterBlock63 :
    VerifiedClusterBlock ⟨6100, 171251, some 171233⟩ ⟨6200, 174137, some 174121⟩ := by
  refine ⟨primes63_0, lengths63, primes63_0_eq, ?_, by decide +kernel⟩
  exact (encodedLengths_eq 6100 100 (by decide) (by decide +kernel)).trans (by decide +kernel)

private def segment64_0 : List ℕ := [174137, 174143, 174149, 174157, 174169, 174197, 174221, 174241, 174257, 174259, 174263, 174281, 174289, 174299, 174311, 174329, 174331]

private theorem segment64_0_eq : primesIn 174137 174337 = segment64_0 := by decide +kernel

private def segment64_1 : List ℕ := [174337, 174347, 174367, 174389, 174407, 174413, 174431, 174443, 174457, 174467, 174469, 174481, 174487, 174491, 174527, 174533]

private theorem segment64_1_eq : primesIn 174337 174537 = segment64_1 := by decide +kernel

private def segment64_2 : List ℕ := [174569, 174571, 174583, 174599, 174613, 174617, 174631, 174637, 174649, 174653, 174659, 174673, 174679, 174703, 174721]

private theorem segment64_2_eq : primesIn 174537 174737 = segment64_2 := by decide +kernel

private def segment64_3 : List ℕ := [174737, 174749, 174761, 174763, 174767, 174773, 174799, 174821, 174829, 174851, 174859, 174877, 174893, 174901, 174907, 174917, 174929, 174931]

private theorem segment64_3_eq : primesIn 174737 174937 = segment64_3 := by decide +kernel

private def segment64_4 : List ℕ := [174943, 174959, 174989, 174991, 175003, 175013, 175039, 175061, 175067, 175069, 175079, 175081, 175103, 175129]

private theorem segment64_4_eq : primesIn 174937 175137 = segment64_4 := by decide +kernel

private def segment64_5 : List ℕ := [175141, 175211, 175229, 175261, 175267, 175277, 175291, 175303, 175309, 175327, 175333]

private theorem segment64_5_eq : primesIn 175137 175337 = segment64_5 := by decide +kernel

private def segment64_6 : List ℕ := [175349, 175361, 175391, 175393, 175403, 175411, 175433, 175447, 175453, 175463, 175481, 175493, 175499, 175519, 175523]

private theorem segment64_6_eq : primesIn 175337 175537 = segment64_6 := by decide +kernel

private def segment64_7 : List ℕ := [175543, 175573, 175601, 175621, 175631, 175633, 175649, 175663, 175673, 175687, 175691, 175699, 175709, 175723, 175727]

private theorem segment64_7_eq : primesIn 175537 175737 = segment64_7 := by decide +kernel

private def segment64_8 : List ℕ := [175753, 175757, 175759, 175781, 175783, 175811, 175829, 175837, 175843, 175853, 175859, 175873, 175891, 175897, 175909, 175919]

private theorem segment64_8_eq : primesIn 175737 175937 = segment64_8 := by decide +kernel

private def segment64_9 : List ℕ := [175937, 175939, 175949, 175961, 175963, 175979, 175991, 175993, 176017, 176021, 176023, 176041, 176047, 176051, 176053, 176063, 176081, 176087, 176089, 176123, 176129]

private theorem segment64_9_eq : primesIn 175937 176137 = segment64_9 := by decide +kernel

private def segment64_10 : List ℕ := [176153, 176159, 176161, 176179, 176191, 176201, 176207, 176213, 176221, 176227, 176237, 176243, 176261, 176299, 176303, 176317, 176321, 176327, 176329, 176333]

private theorem segment64_10_eq : primesIn 176137 176337 = segment64_10 := by decide +kernel

private def segment64_11 : List ℕ := [176347, 176353, 176357, 176369, 176383, 176389, 176401, 176413, 176417, 176419, 176431, 176459, 176461, 176467, 176489, 176497, 176503, 176507, 176509, 176521, 176531]

private theorem segment64_11_eq : primesIn 176337 176537 = segment64_11 := by decide +kernel

private def segment64_12 : List ℕ := [176537, 176549, 176551, 176557, 176573, 176591, 176597, 176599, 176609, 176611, 176629]

private theorem segment64_12_eq : primesIn 176537 176641 = segment64_12 := by decide +kernel

private def primes64_12 : List ℕ := segment64_12

private theorem primes64_12_eq : primesIn 176537 176641 = primes64_12 :=
  segment64_12_eq

private def primes64_11 : List ℕ := segment64_11 ++ primes64_12

private theorem primes64_11_eq : primesIn 176337 176641 = primes64_11 := by
  unfold primes64_11
  exact primesIn_join_checked (a := 176337) (b := 176537) (c := 176641)
    (xs := segment64_11) (ys := primes64_12) (by decide) (by decide)
    segment64_11_eq primes64_12_eq

private def primes64_10 : List ℕ := segment64_10 ++ primes64_11

private theorem primes64_10_eq : primesIn 176137 176641 = primes64_10 := by
  unfold primes64_10
  exact primesIn_join_checked (a := 176137) (b := 176337) (c := 176641)
    (xs := segment64_10) (ys := primes64_11) (by decide) (by decide)
    segment64_10_eq primes64_11_eq

private def primes64_9 : List ℕ := segment64_9 ++ primes64_10

private theorem primes64_9_eq : primesIn 175937 176641 = primes64_9 := by
  unfold primes64_9
  exact primesIn_join_checked (a := 175937) (b := 176137) (c := 176641)
    (xs := segment64_9) (ys := primes64_10) (by decide) (by decide)
    segment64_9_eq primes64_10_eq

private def primes64_8 : List ℕ := segment64_8 ++ primes64_9

private theorem primes64_8_eq : primesIn 175737 176641 = primes64_8 := by
  unfold primes64_8
  exact primesIn_join_checked (a := 175737) (b := 175937) (c := 176641)
    (xs := segment64_8) (ys := primes64_9) (by decide) (by decide)
    segment64_8_eq primes64_9_eq

private def primes64_7 : List ℕ := segment64_7 ++ primes64_8

private theorem primes64_7_eq : primesIn 175537 176641 = primes64_7 := by
  unfold primes64_7
  exact primesIn_join_checked (a := 175537) (b := 175737) (c := 176641)
    (xs := segment64_7) (ys := primes64_8) (by decide) (by decide)
    segment64_7_eq primes64_8_eq

private def primes64_6 : List ℕ := segment64_6 ++ primes64_7

private theorem primes64_6_eq : primesIn 175337 176641 = primes64_6 := by
  unfold primes64_6
  exact primesIn_join_checked (a := 175337) (b := 175537) (c := 176641)
    (xs := segment64_6) (ys := primes64_7) (by decide) (by decide)
    segment64_6_eq primes64_7_eq

private def primes64_5 : List ℕ := segment64_5 ++ primes64_6

private theorem primes64_5_eq : primesIn 175137 176641 = primes64_5 := by
  unfold primes64_5
  exact primesIn_join_checked (a := 175137) (b := 175337) (c := 176641)
    (xs := segment64_5) (ys := primes64_6) (by decide) (by decide)
    segment64_5_eq primes64_6_eq

private def primes64_4 : List ℕ := segment64_4 ++ primes64_5

private theorem primes64_4_eq : primesIn 174937 176641 = primes64_4 := by
  unfold primes64_4
  exact primesIn_join_checked (a := 174937) (b := 175137) (c := 176641)
    (xs := segment64_4) (ys := primes64_5) (by decide) (by decide)
    segment64_4_eq primes64_5_eq

private def primes64_3 : List ℕ := segment64_3 ++ primes64_4

private theorem primes64_3_eq : primesIn 174737 176641 = primes64_3 := by
  unfold primes64_3
  exact primesIn_join_checked (a := 174737) (b := 174937) (c := 176641)
    (xs := segment64_3) (ys := primes64_4) (by decide) (by decide)
    segment64_3_eq primes64_4_eq

private def primes64_2 : List ℕ := segment64_2 ++ primes64_3

private theorem primes64_2_eq : primesIn 174537 176641 = primes64_2 := by
  unfold primes64_2
  exact primesIn_join_checked (a := 174537) (b := 174737) (c := 176641)
    (xs := segment64_2) (ys := primes64_3) (by decide) (by decide)
    segment64_2_eq primes64_3_eq

private def primes64_1 : List ℕ := segment64_1 ++ primes64_2

private theorem primes64_1_eq : primesIn 174337 176641 = primes64_1 := by
  unfold primes64_1
  exact primesIn_join_checked (a := 174337) (b := 174537) (c := 176641)
    (xs := segment64_1) (ys := primes64_2) (by decide) (by decide)
    segment64_1_eq primes64_2_eq

private def primes64_0 : List ℕ := segment64_0 ++ primes64_1

private theorem primes64_0_eq : primesIn 174137 176641 = primes64_0 := by
  unfold primes64_0
  exact primesIn_join_checked (a := 174137) (b := 174337) (c := 176641)
    (xs := segment64_0) (ys := primes64_1) (by decide) (by decide)
    segment64_0_eq primes64_1_eq

private def lengths64 : List ℕ := [4, 1, 1, 1, 1, 3, 3, 1, 4, 1, 1, 2, 1, 1, 3, 3, 2, 2, 1, 1, 2, 2, 3, 2, 1, 1, 1, 1, 4, 1, 2, 2, 1, 4, 2, 1, 1, 2, 2, 1, 5, 1, 1, 1, 1, 1, 3, 1, 2, 2, 1, 1, 4, 1, 3, 1, 2, 2, 1, 1, 1, 3, 1, 2, 4, 2, 3, 2, 1, 5, 1, 2, 2, 3, 2, 1, 2, 3, 5, 3, 2, 3, 1, 8, 1, 2, 5, 3, 1, 2, 1, 3, 1, 3, 5, 3, 3, 1, 5, 1]

theorem clusterBlock64 :
    VerifiedClusterBlock ⟨6200, 174137, some 174121⟩ ⟨6300, 176641, some 176629⟩ := by
  refine ⟨primes64_0, lengths64, primes64_0_eq, ?_, by decide +kernel⟩
  exact (encodedLengths_eq 6200 100 (by decide) (by decide +kernel)).trans (by decide +kernel)
