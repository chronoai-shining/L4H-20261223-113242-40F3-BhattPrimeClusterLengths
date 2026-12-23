import Blocks

private def segment100_0 : List ℕ := [273997, 274007, 274019, 274033, 274061, 274069, 274081, 274093, 274103, 274117, 274121, 274123, 274139, 274147, 274163, 274171, 274177, 274187]

private theorem segment100_0_eq : primesIn 273997 274197 = segment100_0 := by decide +kernel

private def segment100_1 : List ℕ := [274199, 274201, 274213, 274223, 274237, 274243, 274259, 274271, 274277, 274283, 274301, 274333, 274349, 274357, 274361]

private theorem segment100_1_eq : primesIn 274197 274397 = segment100_1 := by decide +kernel

private def segment100_2 : List ℕ := [274403, 274423, 274441, 274451, 274453, 274457, 274471, 274489, 274517, 274529, 274579, 274583, 274591]

private theorem segment100_2_eq : primesIn 274397 274597 = segment100_2 := by decide +kernel

private def segment100_3 : List ℕ := [274609, 274627, 274661, 274667, 274679, 274693, 274697, 274709, 274711, 274723, 274739, 274751, 274777, 274783, 274787]

private theorem segment100_3_eq : primesIn 274597 274797 = segment100_3 := by decide +kernel

private def segment100_4 : List ℕ := [274811, 274817, 274829, 274831, 274837, 274843, 274847, 274853, 274861, 274867, 274871, 274889, 274909, 274931, 274943, 274951, 274957, 274961, 274973, 274993]

private theorem segment100_4_eq : primesIn 274797 274997 = segment100_4 := by decide +kernel

private def segment100_5 : List ℕ := [275003, 275027, 275039, 275047, 275053, 275059, 275083, 275087, 275129, 275131, 275147, 275153, 275159, 275161, 275167, 275183]

private theorem segment100_5_eq : primesIn 274997 275197 = segment100_5 := by decide +kernel

private def segment100_6 : List ℕ := [275201, 275207, 275227, 275251, 275263, 275269, 275299, 275309, 275321, 275323, 275339, 275357, 275371, 275389, 275393]

private theorem segment100_6_eq : primesIn 275197 275397 = segment100_6 := by decide +kernel

private def segment100_7 : List ℕ := [275399, 275419, 275423, 275447, 275449, 275453, 275459, 275461, 275489, 275491, 275503, 275521, 275531, 275543, 275549, 275573, 275579, 275581, 275591, 275593]

private theorem segment100_7_eq : primesIn 275397 275597 = segment100_7 := by decide +kernel

private def segment100_8 : List ℕ := [275599, 275623, 275641, 275651, 275657, 275669, 275677, 275699, 275711, 275719, 275729, 275741, 275767, 275773, 275783]

private theorem segment100_8_eq : primesIn 275597 275797 = segment100_8 := by decide +kernel

private def segment100_9 : List ℕ := [275813, 275827, 275837, 275881, 275897, 275911, 275917, 275921, 275923, 275929, 275939, 275941, 275963, 275969, 275981, 275987]

private theorem segment100_9_eq : primesIn 275797 275997 = segment100_9 := by decide +kernel

private def segment100_10 : List ℕ := [275999, 276007, 276011, 276019, 276037, 276041, 276043, 276047, 276049, 276079, 276083, 276091, 276113, 276137, 276151, 276173, 276181, 276187, 276191]

private theorem segment100_10_eq : primesIn 275997 276197 = segment100_10 := by decide +kernel

private def segment100_11 : List ℕ := [276209, 276229, 276239, 276247, 276251, 276257, 276277, 276293, 276319, 276323, 276337, 276343, 276347, 276359, 276371, 276373, 276389]

private theorem segment100_11_eq : primesIn 276197 276397 = segment100_11 := by decide +kernel

private def segment100_12 : List ℕ := [276401, 276439, 276443, 276449, 276461, 276467, 276487]

private theorem segment100_12_eq : primesIn 276397 276499 = segment100_12 := by decide +kernel

private def primes100_12 : List ℕ := segment100_12

private theorem primes100_12_eq : primesIn 276397 276499 = primes100_12 :=
  segment100_12_eq

private def primes100_11 : List ℕ := segment100_11 ++ primes100_12

private theorem primes100_11_eq : primesIn 276197 276499 = primes100_11 := by
  unfold primes100_11
  exact primesIn_join_checked (a := 276197) (b := 276397) (c := 276499)
    (xs := segment100_11) (ys := primes100_12) (by decide) (by decide)
    segment100_11_eq primes100_12_eq

private def primes100_10 : List ℕ := segment100_10 ++ primes100_11

private theorem primes100_10_eq : primesIn 275997 276499 = primes100_10 := by
  unfold primes100_10
  exact primesIn_join_checked (a := 275997) (b := 276197) (c := 276499)
    (xs := segment100_10) (ys := primes100_11) (by decide) (by decide)
    segment100_10_eq primes100_11_eq

private def primes100_9 : List ℕ := segment100_9 ++ primes100_10

private theorem primes100_9_eq : primesIn 275797 276499 = primes100_9 := by
  unfold primes100_9
  exact primesIn_join_checked (a := 275797) (b := 275997) (c := 276499)
    (xs := segment100_9) (ys := primes100_10) (by decide) (by decide)
    segment100_9_eq primes100_10_eq

private def primes100_8 : List ℕ := segment100_8 ++ primes100_9

private theorem primes100_8_eq : primesIn 275597 276499 = primes100_8 := by
  unfold primes100_8
  exact primesIn_join_checked (a := 275597) (b := 275797) (c := 276499)
    (xs := segment100_8) (ys := primes100_9) (by decide) (by decide)
    segment100_8_eq primes100_9_eq

private def primes100_7 : List ℕ := segment100_7 ++ primes100_8

private theorem primes100_7_eq : primesIn 275397 276499 = primes100_7 := by
  unfold primes100_7
  exact primesIn_join_checked (a := 275397) (b := 275597) (c := 276499)
    (xs := segment100_7) (ys := primes100_8) (by decide) (by decide)
    segment100_7_eq primes100_8_eq

private def primes100_6 : List ℕ := segment100_6 ++ primes100_7

private theorem primes100_6_eq : primesIn 275197 276499 = primes100_6 := by
  unfold primes100_6
  exact primesIn_join_checked (a := 275197) (b := 275397) (c := 276499)
    (xs := segment100_6) (ys := primes100_7) (by decide) (by decide)
    segment100_6_eq primes100_7_eq

private def primes100_5 : List ℕ := segment100_5 ++ primes100_6

private theorem primes100_5_eq : primesIn 274997 276499 = primes100_5 := by
  unfold primes100_5
  exact primesIn_join_checked (a := 274997) (b := 275197) (c := 276499)
    (xs := segment100_5) (ys := primes100_6) (by decide) (by decide)
    segment100_5_eq primes100_6_eq

private def primes100_4 : List ℕ := segment100_4 ++ primes100_5

private theorem primes100_4_eq : primesIn 274797 276499 = primes100_4 := by
  unfold primes100_4
  exact primesIn_join_checked (a := 274797) (b := 274997) (c := 276499)
    (xs := segment100_4) (ys := primes100_5) (by decide) (by decide)
    segment100_4_eq primes100_5_eq

private def primes100_3 : List ℕ := segment100_3 ++ primes100_4

private theorem primes100_3_eq : primesIn 274597 276499 = primes100_3 := by
  unfold primes100_3
  exact primesIn_join_checked (a := 274597) (b := 274797) (c := 276499)
    (xs := segment100_3) (ys := primes100_4) (by decide) (by decide)
    segment100_3_eq primes100_4_eq

private def primes100_2 : List ℕ := segment100_2 ++ primes100_3

private theorem primes100_2_eq : primesIn 274397 276499 = primes100_2 := by
  unfold primes100_2
  exact primesIn_join_checked (a := 274397) (b := 274597) (c := 276499)
    (xs := segment100_2) (ys := primes100_3) (by decide) (by decide)
    segment100_2_eq primes100_3_eq

private def primes100_1 : List ℕ := segment100_1 ++ primes100_2

private theorem primes100_1_eq : primesIn 274197 276499 = primes100_1 := by
  unfold primes100_1
  exact primesIn_join_checked (a := 274197) (b := 274397) (c := 276499)
    (xs := segment100_1) (ys := primes100_2) (by decide) (by decide)
    segment100_1_eq primes100_2_eq

private def primes100_0 : List ℕ := segment100_0 ++ primes100_1

private theorem primes100_0_eq : primesIn 273997 276499 = primes100_0 := by
  unfold primes100_0
  exact primesIn_join_checked (a := 273997) (b := 274197) (c := 276499)
    (xs := segment100_0) (ys := primes100_1) (by decide) (by decide)
    segment100_0_eq primes100_1_eq

private def lengths100 : List ℕ := [2, 1, 1, 2, 1, 2, 3, 2, 4, 2, 2, 2, 1, 3, 1, 1, 3, 1, 1, 4, 1, 1, 1, 1, 3, 1, 1, 2, 1, 2, 2, 1, 1, 1, 3, 2, 9, 1, 1, 1, 4, 1, 2, 1, 4, 2, 2, 5, 1, 2, 1, 1, 2, 2, 2, 1, 1, 1, 3, 2, 5, 2, 1, 2, 2, 6, 1, 3, 2, 1, 3, 1, 3, 1, 2, 1, 1, 7, 2, 2, 4, 5, 3, 1, 1, 1, 4, 1, 5, 1, 1, 2, 3, 1, 2, 1, 1, 3, 2, 1]

theorem clusterBlock100 :
    VerifiedClusterBlock ⟨9800, 273997, some 273979⟩ ⟨9900, 276499, some 276487⟩ := by
  refine ⟨primes100_0, lengths100, primes100_0_eq, ?_, by decide +kernel⟩
  exact (encodedLengths_eq 9800 100 (by decide) (by decide +kernel)).trans (by decide +kernel)

private def segment101_0 : List ℕ := [276499, 276503, 276517, 276527, 276553, 276557, 276581, 276587, 276589, 276593, 276599, 276623, 276629, 276637, 276671, 276673]

private theorem segment101_0_eq : primesIn 276499 276699 = segment101_0 := by decide +kernel

private def segment101_1 : List ℕ := [276707, 276721, 276739, 276763, 276767, 276779, 276781, 276817, 276821, 276823, 276827, 276833, 276839, 276847, 276869, 276883]

private theorem segment101_1_eq : primesIn 276699 276899 = segment101_1 := by decide +kernel

private def segment101_2 : List ℕ := [276901, 276907, 276917, 276919, 276929, 276949, 276953, 276961, 276977, 277003, 277007, 277021, 277051, 277063, 277073, 277087, 277097]

private theorem segment101_2_eq : primesIn 276899 277099 = segment101_2 := by decide +kernel

private def segment101_3 : List ℕ := [277099, 277157, 277163, 277169, 277177, 277183, 277213, 277217, 277223, 277231, 277247, 277259, 277261, 277273, 277279, 277297]

private theorem segment101_3_eq : primesIn 277099 277299 = segment101_3 := by decide +kernel

private def segment101_4 : List ℕ := [277301, 277309, 277331, 277363, 277373, 277411, 277421, 277427, 277429, 277483, 277493]

private theorem segment101_4_eq : primesIn 277299 277499 = segment101_4 := by decide +kernel

private def segment101_5 : List ℕ := [277499, 277513, 277531, 277547, 277549, 277567, 277577, 277579, 277597, 277601, 277603, 277637, 277639, 277643, 277657, 277663, 277687, 277691]

private theorem segment101_5_eq : primesIn 277499 277699 = segment101_5 := by decide +kernel

private def segment101_6 : List ℕ := [277703, 277741, 277747, 277751, 277757, 277787, 277789, 277793, 277813, 277829, 277847, 277859, 277883, 277889, 277891, 277897]

private theorem segment101_6_eq : primesIn 277699 277899 = segment101_6 := by decide +kernel

private def segment101_7 : List ℕ := [277903, 277919, 277961, 277993, 277999, 278017, 278029, 278041, 278051, 278063, 278071, 278087]

private theorem segment101_7_eq : primesIn 277899 278099 = segment101_7 := by decide +kernel

private def segment101_8 : List ℕ := [278111, 278119, 278123, 278143, 278147, 278149, 278177, 278191, 278207, 278209, 278219, 278227, 278233, 278237, 278261, 278269, 278279]

private theorem segment101_8_eq : primesIn 278099 278299 = segment101_8 := by decide +kernel

private def segment101_9 : List ℕ := [278321, 278329, 278347, 278353, 278363, 278387, 278393, 278413, 278437, 278459, 278479, 278489, 278491, 278497]

private theorem segment101_9_eq : primesIn 278299 278499 = segment101_9 := by decide +kernel

private def segment101_10 : List ℕ := [278501, 278503, 278543, 278549, 278557, 278561, 278563, 278581, 278591, 278609, 278611, 278617, 278623, 278627, 278639, 278651, 278671, 278687, 278689]

private theorem segment101_10_eq : primesIn 278499 278699 = segment101_10 := by decide +kernel

private def segment101_11 : List ℕ := [278701, 278717, 278741, 278743, 278753, 278767, 278801, 278807, 278809, 278813, 278819, 278827, 278843, 278849, 278867, 278879, 278881, 278891]

private theorem segment101_11_eq : primesIn 278699 278899 = segment101_11 := by decide +kernel

private def segment101_12 : List ℕ := [278903, 278909, 278911, 278917, 278947, 278981, 279001, 279007, 279023, 279029, 279047, 279073]

private theorem segment101_12_eq : primesIn 278899 279099 = segment101_12 := by decide +kernel

private def segment101_13 : List ℕ := [279109, 279119, 279121, 279127, 279131, 279137, 279143, 279173, 279179, 279187, 279203, 279211, 279221, 279269]

private theorem segment101_13_eq : primesIn 279099 279299 = segment101_13 := by decide +kernel

private def segment101_14 : List ℕ := [279311, 279317, 279329, 279337, 279353, 279397, 279407, 279413, 279421, 279431, 279443, 279451]

private theorem segment101_14_eq : primesIn 279299 279479 = segment101_14 := by decide +kernel

private def primes101_14 : List ℕ := segment101_14

private theorem primes101_14_eq : primesIn 279299 279479 = primes101_14 :=
  segment101_14_eq

private def primes101_13 : List ℕ := segment101_13 ++ primes101_14

private theorem primes101_13_eq : primesIn 279099 279479 = primes101_13 := by
  unfold primes101_13
  exact primesIn_join_checked (a := 279099) (b := 279299) (c := 279479)
    (xs := segment101_13) (ys := primes101_14) (by decide) (by decide)
    segment101_13_eq primes101_14_eq

private def primes101_12 : List ℕ := segment101_12 ++ primes101_13

private theorem primes101_12_eq : primesIn 278899 279479 = primes101_12 := by
  unfold primes101_12
  exact primesIn_join_checked (a := 278899) (b := 279099) (c := 279479)
    (xs := segment101_12) (ys := primes101_13) (by decide) (by decide)
    segment101_12_eq primes101_13_eq

private def primes101_11 : List ℕ := segment101_11 ++ primes101_12

private theorem primes101_11_eq : primesIn 278699 279479 = primes101_11 := by
  unfold primes101_11
  exact primesIn_join_checked (a := 278699) (b := 278899) (c := 279479)
    (xs := segment101_11) (ys := primes101_12) (by decide) (by decide)
    segment101_11_eq primes101_12_eq

private def primes101_10 : List ℕ := segment101_10 ++ primes101_11

private theorem primes101_10_eq : primesIn 278499 279479 = primes101_10 := by
  unfold primes101_10
  exact primesIn_join_checked (a := 278499) (b := 278699) (c := 279479)
    (xs := segment101_10) (ys := primes101_11) (by decide) (by decide)
    segment101_10_eq primes101_11_eq

private def primes101_9 : List ℕ := segment101_9 ++ primes101_10

private theorem primes101_9_eq : primesIn 278299 279479 = primes101_9 := by
  unfold primes101_9
  exact primesIn_join_checked (a := 278299) (b := 278499) (c := 279479)
    (xs := segment101_9) (ys := primes101_10) (by decide) (by decide)
    segment101_9_eq primes101_10_eq

private def primes101_8 : List ℕ := segment101_8 ++ primes101_9

private theorem primes101_8_eq : primesIn 278099 279479 = primes101_8 := by
  unfold primes101_8
  exact primesIn_join_checked (a := 278099) (b := 278299) (c := 279479)
    (xs := segment101_8) (ys := primes101_9) (by decide) (by decide)
    segment101_8_eq primes101_9_eq

private def primes101_7 : List ℕ := segment101_7 ++ primes101_8

private theorem primes101_7_eq : primesIn 277899 279479 = primes101_7 := by
  unfold primes101_7
  exact primesIn_join_checked (a := 277899) (b := 278099) (c := 279479)
    (xs := segment101_7) (ys := primes101_8) (by decide) (by decide)
    segment101_7_eq primes101_8_eq

private def primes101_6 : List ℕ := segment101_6 ++ primes101_7

private theorem primes101_6_eq : primesIn 277699 279479 = primes101_6 := by
  unfold primes101_6
  exact primesIn_join_checked (a := 277699) (b := 277899) (c := 279479)
    (xs := segment101_6) (ys := primes101_7) (by decide) (by decide)
    segment101_6_eq primes101_7_eq

private def primes101_5 : List ℕ := segment101_5 ++ primes101_6

private theorem primes101_5_eq : primesIn 277499 279479 = primes101_5 := by
  unfold primes101_5
  exact primesIn_join_checked (a := 277499) (b := 277699) (c := 279479)
    (xs := segment101_5) (ys := primes101_6) (by decide) (by decide)
    segment101_5_eq primes101_6_eq

private def primes101_4 : List ℕ := segment101_4 ++ primes101_5

private theorem primes101_4_eq : primesIn 277299 279479 = primes101_4 := by
  unfold primes101_4
  exact primesIn_join_checked (a := 277299) (b := 277499) (c := 279479)
    (xs := segment101_4) (ys := primes101_5) (by decide) (by decide)
    segment101_4_eq primes101_5_eq

private def primes101_3 : List ℕ := segment101_3 ++ primes101_4

private theorem primes101_3_eq : primesIn 277099 279479 = primes101_3 := by
  unfold primes101_3
  exact primesIn_join_checked (a := 277099) (b := 277299) (c := 279479)
    (xs := segment101_3) (ys := primes101_4) (by decide) (by decide)
    segment101_3_eq primes101_4_eq

private def primes101_2 : List ℕ := segment101_2 ++ primes101_3

private theorem primes101_2_eq : primesIn 276899 279479 = primes101_2 := by
  unfold primes101_2
  exact primesIn_join_checked (a := 276899) (b := 277099) (c := 279479)
    (xs := segment101_2) (ys := primes101_3) (by decide) (by decide)
    segment101_2_eq primes101_3_eq

private def primes101_1 : List ℕ := segment101_1 ++ primes101_2

private theorem primes101_1_eq : primesIn 276699 279479 = primes101_1 := by
  unfold primes101_1
  exact primesIn_join_checked (a := 276699) (b := 276899) (c := 279479)
    (xs := segment101_1) (ys := primes101_2) (by decide) (by decide)
    segment101_1_eq primes101_2_eq

private def primes101_0 : List ℕ := segment101_0 ++ primes101_1

private theorem primes101_0_eq : primesIn 276499 279479 = primes101_0 := by
  unfold primes101_0
  exact primesIn_join_checked (a := 276499) (b := 276699) (c := 279479)
    (xs := segment101_0) (ys := primes101_1) (by decide) (by decide)
    segment101_0_eq primes101_1_eq

private def lengths101 : List ℕ := [2, 2, 2, 5, 3, 2, 1, 1, 1, 2, 2, 7, 1, 1, 5, 3, 1, 2, 1, 1, 2, 3, 5, 4, 1, 2, 2, 3, 1, 2, 4, 3, 1, 1, 2, 3, 3, 3, 2, 2, 1, 4, 3, 1, 1, 1, 1, 5, 1, 1, 2, 1, 1, 2, 2, 1, 3, 3, 1, 1, 6, 3, 2, 3, 2, 1, 1, 1, 6, 5, 2, 5, 1, 1, 1, 2, 1, 1, 3, 1, 6, 2, 1, 3, 4, 1, 1, 2, 2, 1, 1, 7, 3, 3, 1, 2, 2, 1, 5, 2]

theorem clusterBlock101 :
    VerifiedClusterBlock ⟨9900, 276499, some 276487⟩ ⟨10000, 279479, some 279451⟩ := by
  refine ⟨primes101_0, lengths101, primes101_0_eq, ?_, by decide +kernel⟩
  exact (encodedLengths_eq 9900 100 (by decide) (by decide +kernel)).trans (by decide +kernel)
