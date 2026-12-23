import Blocks

private def segment95_0 : List ℕ := [259681, 259691, 259697, 259717, 259723, 259733, 259751, 259771, 259781, 259783, 259801, 259813, 259823, 259829, 259837, 259841, 259867]

private theorem segment95_0_eq : primesIn 259681 259881 = segment95_0 := by decide +kernel

private def segment95_1 : List ℕ := [259907, 259933, 259937, 259943, 259949, 259967, 259991, 259993, 260003, 260009, 260011, 260017, 260023, 260047]

private theorem segment95_1_eq : primesIn 259881 260081 = segment95_1 := by decide +kernel

private def segment95_2 : List ℕ := [260081, 260089, 260111, 260137, 260171, 260179, 260189, 260191, 260201, 260207, 260209, 260213, 260231, 260263, 260269]

private theorem segment95_2_eq : primesIn 260081 260281 = segment95_2 := by decide +kernel

private def segment95_3 : List ℕ := [260317, 260329, 260339, 260363, 260387, 260399, 260411, 260413, 260417, 260419, 260441, 260453, 260461, 260467]

private theorem segment95_3_eq : primesIn 260281 260481 = segment95_3 := by decide +kernel

private def segment95_4 : List ℕ := [260483, 260489, 260527, 260539, 260543, 260549, 260551, 260569, 260573, 260581, 260587, 260609, 260629, 260647, 260651, 260671, 260677]

private theorem segment95_4_eq : primesIn 260481 260681 = segment95_4 := by decide +kernel

private def segment95_5 : List ℕ := [260713, 260717, 260723, 260747, 260753, 260761, 260773, 260791, 260807, 260809, 260849, 260857, 260861, 260863, 260873, 260879]

private theorem segment95_5_eq : primesIn 260681 260881 = segment95_5 := by decide +kernel

private def segment95_6 : List ℕ := [260893, 260921, 260941, 260951, 260959, 260969, 260983, 260987, 260999, 261011, 261013, 261017, 261031, 261043, 261059, 261061, 261071, 261077]

private theorem segment95_6_eq : primesIn 260881 261081 = segment95_6 := by decide +kernel

private def segment95_7 : List ℕ := [261089, 261101, 261127, 261167, 261169, 261223, 261229, 261241, 261251, 261271]

private theorem segment95_7_eq : primesIn 261081 261281 = segment95_7 := by decide +kernel

private def segment95_8 : List ℕ := [261281, 261301, 261323, 261329, 261337, 261347, 261353, 261379, 261389, 261407, 261427, 261431, 261433, 261439, 261451, 261463, 261467]

private theorem segment95_8_eq : primesIn 261281 261481 = segment95_8 := by decide +kernel

private def segment95_9 : List ℕ := [261509, 261523, 261529, 261557, 261563, 261577, 261581, 261587, 261593, 261601, 261619, 261631, 261637, 261641, 261643, 261673]

private theorem segment95_9_eq : primesIn 261481 261681 = segment95_9 := by decide +kernel

private def segment95_10 : List ℕ := [261697, 261707, 261713, 261721, 261739, 261757, 261761, 261773, 261787, 261791, 261799, 261823, 261847]

private theorem segment95_10_eq : primesIn 261681 261881 = segment95_10 := by decide +kernel

private def segment95_11 : List ℕ := [261881, 261887, 261917, 261959, 261971, 261973, 261977, 261983, 262007, 262027, 262049, 262051, 262069, 262079]

private theorem segment95_11_eq : primesIn 261881 262081 = segment95_11 := by decide +kernel

private def segment95_12 : List ℕ := [262103, 262109, 262111, 262121, 262127, 262133, 262139, 262147, 262151, 262153, 262187, 262193, 262217, 262231, 262237, 262253, 262261, 262271]

private theorem segment95_12_eq : primesIn 262081 262281 = segment95_12 := by decide +kernel

private def segment95_13 : List ℕ := [262303, 262313, 262321, 262331, 262337, 262349, 262351, 262369, 262387, 262391, 262399, 262411, 262433, 262459, 262469]

private theorem segment95_13_eq : primesIn 262281 262481 = segment95_13 := by decide +kernel

private def segment95_14 : List ℕ := [262489, 262501, 262511, 262513, 262519, 262541, 262543, 262553]

private theorem segment95_14_eq : primesIn 262481 262567 = segment95_14 := by decide +kernel

private def primes95_14 : List ℕ := segment95_14

private theorem primes95_14_eq : primesIn 262481 262567 = primes95_14 :=
  segment95_14_eq

private def primes95_13 : List ℕ := segment95_13 ++ primes95_14

private theorem primes95_13_eq : primesIn 262281 262567 = primes95_13 := by
  unfold primes95_13
  exact primesIn_join_checked (a := 262281) (b := 262481) (c := 262567)
    (xs := segment95_13) (ys := primes95_14) (by decide) (by decide)
    segment95_13_eq primes95_14_eq

private def primes95_12 : List ℕ := segment95_12 ++ primes95_13

private theorem primes95_12_eq : primesIn 262081 262567 = primes95_12 := by
  unfold primes95_12
  exact primesIn_join_checked (a := 262081) (b := 262281) (c := 262567)
    (xs := segment95_12) (ys := primes95_13) (by decide) (by decide)
    segment95_12_eq primes95_13_eq

private def primes95_11 : List ℕ := segment95_11 ++ primes95_12

private theorem primes95_11_eq : primesIn 261881 262567 = primes95_11 := by
  unfold primes95_11
  exact primesIn_join_checked (a := 261881) (b := 262081) (c := 262567)
    (xs := segment95_11) (ys := primes95_12) (by decide) (by decide)
    segment95_11_eq primes95_12_eq

private def primes95_10 : List ℕ := segment95_10 ++ primes95_11

private theorem primes95_10_eq : primesIn 261681 262567 = primes95_10 := by
  unfold primes95_10
  exact primesIn_join_checked (a := 261681) (b := 261881) (c := 262567)
    (xs := segment95_10) (ys := primes95_11) (by decide) (by decide)
    segment95_10_eq primes95_11_eq

private def primes95_9 : List ℕ := segment95_9 ++ primes95_10

private theorem primes95_9_eq : primesIn 261481 262567 = primes95_9 := by
  unfold primes95_9
  exact primesIn_join_checked (a := 261481) (b := 261681) (c := 262567)
    (xs := segment95_9) (ys := primes95_10) (by decide) (by decide)
    segment95_9_eq primes95_10_eq

private def primes95_8 : List ℕ := segment95_8 ++ primes95_9

private theorem primes95_8_eq : primesIn 261281 262567 = primes95_8 := by
  unfold primes95_8
  exact primesIn_join_checked (a := 261281) (b := 261481) (c := 262567)
    (xs := segment95_8) (ys := primes95_9) (by decide) (by decide)
    segment95_8_eq primes95_9_eq

private def primes95_7 : List ℕ := segment95_7 ++ primes95_8

private theorem primes95_7_eq : primesIn 261081 262567 = primes95_7 := by
  unfold primes95_7
  exact primesIn_join_checked (a := 261081) (b := 261281) (c := 262567)
    (xs := segment95_7) (ys := primes95_8) (by decide) (by decide)
    segment95_7_eq primes95_8_eq

private def primes95_6 : List ℕ := segment95_6 ++ primes95_7

private theorem primes95_6_eq : primesIn 260881 262567 = primes95_6 := by
  unfold primes95_6
  exact primesIn_join_checked (a := 260881) (b := 261081) (c := 262567)
    (xs := segment95_6) (ys := primes95_7) (by decide) (by decide)
    segment95_6_eq primes95_7_eq

private def primes95_5 : List ℕ := segment95_5 ++ primes95_6

private theorem primes95_5_eq : primesIn 260681 262567 = primes95_5 := by
  unfold primes95_5
  exact primesIn_join_checked (a := 260681) (b := 260881) (c := 262567)
    (xs := segment95_5) (ys := primes95_6) (by decide) (by decide)
    segment95_5_eq primes95_6_eq

private def primes95_4 : List ℕ := segment95_4 ++ primes95_5

private theorem primes95_4_eq : primesIn 260481 262567 = primes95_4 := by
  unfold primes95_4
  exact primesIn_join_checked (a := 260481) (b := 260681) (c := 262567)
    (xs := segment95_4) (ys := primes95_5) (by decide) (by decide)
    segment95_4_eq primes95_5_eq

private def primes95_3 : List ℕ := segment95_3 ++ primes95_4

private theorem primes95_3_eq : primesIn 260281 262567 = primes95_3 := by
  unfold primes95_3
  exact primesIn_join_checked (a := 260281) (b := 260481) (c := 262567)
    (xs := segment95_3) (ys := primes95_4) (by decide) (by decide)
    segment95_3_eq primes95_4_eq

private def primes95_2 : List ℕ := segment95_2 ++ primes95_3

private theorem primes95_2_eq : primesIn 260081 262567 = primes95_2 := by
  unfold primes95_2
  exact primesIn_join_checked (a := 260081) (b := 260281) (c := 262567)
    (xs := segment95_2) (ys := primes95_3) (by decide) (by decide)
    segment95_2_eq primes95_3_eq

private def primes95_1 : List ℕ := segment95_1 ++ primes95_2

private theorem primes95_1_eq : primesIn 259881 262567 = primes95_1 := by
  unfold primes95_1
  exact primesIn_join_checked (a := 259881) (b := 260081) (c := 262567)
    (xs := segment95_1) (ys := primes95_2) (by decide) (by decide)
    segment95_1_eq primes95_2_eq

private def primes95_0 : List ℕ := segment95_0 ++ primes95_1

private theorem primes95_0_eq : primesIn 259681 262567 = primes95_0 := by
  unfold primes95_0
  exact primesIn_join_checked (a := 259681) (b := 259881) (c := 262567)
    (xs := segment95_0) (ys := primes95_1) (by decide) (by decide)
    segment95_0_eq primes95_1_eq

private def lengths95 : List ℕ := [3, 3, 1, 3, 1, 5, 1, 1, 4, 1, 7, 1, 2, 1, 1, 8, 1, 2, 1, 2, 1, 1, 1, 4, 1, 3, 2, 1, 4, 4, 1, 1, 2, 2, 3, 3, 1, 1, 2, 6, 1, 1, 4, 2, 1, 3, 1, 1, 4, 1, 1, 1, 2, 2, 2, 2, 1, 5, 2, 1, 4, 1, 2, 1, 2, 2, 5, 1, 4, 1, 4, 1, 2, 1, 3, 1, 1, 2, 1, 1, 4, 1, 1, 2, 2, 10, 2, 1, 2, 3, 5, 2, 1, 3, 1, 1, 2, 1, 4, 3]

theorem clusterBlock95 :
    VerifiedClusterBlock ⟨9300, 259681, some 259667⟩ ⟨9400, 262567, some 262553⟩ := by
  refine ⟨primes95_0, lengths95, primes95_0_eq, ?_, by decide +kernel⟩
  exact (encodedLengths_eq 9300 100 (by decide) (by decide +kernel)).trans (by decide +kernel)

private def segment96_0 : List ℕ := [262567, 262583, 262597, 262621, 262627, 262643, 262649, 262651, 262657, 262681, 262693, 262697, 262709, 262723, 262733, 262739, 262741, 262747]

private theorem segment96_0_eq : primesIn 262567 262767 = segment96_0 := by decide +kernel

private def segment96_1 : List ℕ := [262781, 262783, 262807, 262819, 262853, 262877, 262883, 262897, 262901, 262909, 262937, 262949, 262957]

private theorem segment96_1_eq : primesIn 262767 262967 = segment96_1 := by decide +kernel

private def segment96_2 : List ℕ := [262981, 263009, 263023, 263047, 263063, 263071, 263077, 263083, 263089, 263101, 263111, 263119, 263129]

private theorem segment96_2_eq : primesIn 262967 263167 = segment96_2 := by decide +kernel

private def segment96_3 : List ℕ := [263167, 263171, 263183, 263191, 263201, 263209, 263213, 263227, 263239, 263257, 263267, 263269, 263273, 263287, 263293, 263303, 263323]

private theorem segment96_3_eq : primesIn 263167 263367 = segment96_3 := by decide +kernel

private def segment96_4 : List ℕ := [263369, 263383, 263387, 263399, 263401, 263411, 263423, 263429, 263437, 263443, 263489, 263491, 263503, 263513, 263519, 263521, 263533, 263537, 263561]

private theorem segment96_4_eq : primesIn 263367 263567 = segment96_4 := by decide +kernel

private def segment96_5 : List ℕ := [263567, 263573, 263591, 263597, 263609, 263611, 263621, 263647, 263651, 263657, 263677, 263723, 263729, 263737, 263759, 263761]

private theorem segment96_5_eq : primesIn 263567 263767 = segment96_5 := by decide +kernel

private def segment96_6 : List ℕ := [263803, 263819, 263821, 263827, 263843, 263849, 263863, 263867, 263869, 263881, 263899, 263909, 263911, 263927, 263933, 263941, 263951, 263953, 263957]

private theorem segment96_6_eq : primesIn 263767 263967 = segment96_6 := by decide +kernel

private def segment96_7 : List ℕ := [263983, 264007, 264013, 264029, 264031, 264053, 264059, 264071, 264083, 264091, 264101, 264113, 264127, 264133, 264137, 264139]

private theorem segment96_7_eq : primesIn 263967 264167 = segment96_7 := by decide +kernel

private def segment96_8 : List ℕ := [264167, 264169, 264179, 264211, 264221, 264263, 264269, 264283, 264289, 264301, 264323, 264331, 264343, 264349, 264353, 264359]

private theorem segment96_8_eq : primesIn 264167 264367 = segment96_8 := by decide +kernel

private def segment96_9 : List ℕ := [264371, 264391, 264403, 264437, 264443, 264463, 264487, 264527, 264529, 264553, 264559]

private theorem segment96_9_eq : primesIn 264367 264567 = segment96_9 := by decide +kernel

private def segment96_10 : List ℕ := [264577, 264581, 264599, 264601, 264619, 264631, 264637, 264643, 264659, 264697, 264731, 264739, 264743, 264749, 264757, 264763]

private theorem segment96_10_eq : primesIn 264567 264767 = segment96_10 := by decide +kernel

private def segment96_11 : List ℕ := [264769, 264779, 264787, 264791, 264793, 264811, 264827, 264829, 264839, 264871, 264881, 264889, 264893, 264899, 264919, 264931, 264949, 264959, 264961]

private theorem segment96_11_eq : primesIn 264767 264967 = segment96_11 := by decide +kernel

private def segment96_12 : List ℕ := [264977, 264991, 264997, 265003, 265007, 265021, 265037, 265079, 265091, 265093, 265117, 265123, 265129, 265141, 265151, 265157, 265163]

private theorem segment96_12_eq : primesIn 264967 265167 = segment96_12 := by decide +kernel

private def segment96_13 : List ℕ := [265169, 265193, 265207, 265231, 265241, 265247, 265249, 265261, 265271, 265273, 265277, 265313]

private theorem segment96_13_eq : primesIn 265167 265333 = segment96_13 := by decide +kernel

private def primes96_13 : List ℕ := segment96_13

private theorem primes96_13_eq : primesIn 265167 265333 = primes96_13 :=
  segment96_13_eq

private def primes96_12 : List ℕ := segment96_12 ++ primes96_13

private theorem primes96_12_eq : primesIn 264967 265333 = primes96_12 := by
  unfold primes96_12
  exact primesIn_join_checked (a := 264967) (b := 265167) (c := 265333)
    (xs := segment96_12) (ys := primes96_13) (by decide) (by decide)
    segment96_12_eq primes96_13_eq

private def primes96_11 : List ℕ := segment96_11 ++ primes96_12

private theorem primes96_11_eq : primesIn 264767 265333 = primes96_11 := by
  unfold primes96_11
  exact primesIn_join_checked (a := 264767) (b := 264967) (c := 265333)
    (xs := segment96_11) (ys := primes96_12) (by decide) (by decide)
    segment96_11_eq primes96_12_eq

private def primes96_10 : List ℕ := segment96_10 ++ primes96_11

private theorem primes96_10_eq : primesIn 264567 265333 = primes96_10 := by
  unfold primes96_10
  exact primesIn_join_checked (a := 264567) (b := 264767) (c := 265333)
    (xs := segment96_10) (ys := primes96_11) (by decide) (by decide)
    segment96_10_eq primes96_11_eq

private def primes96_9 : List ℕ := segment96_9 ++ primes96_10

private theorem primes96_9_eq : primesIn 264367 265333 = primes96_9 := by
  unfold primes96_9
  exact primesIn_join_checked (a := 264367) (b := 264567) (c := 265333)
    (xs := segment96_9) (ys := primes96_10) (by decide) (by decide)
    segment96_9_eq primes96_10_eq

private def primes96_8 : List ℕ := segment96_8 ++ primes96_9

private theorem primes96_8_eq : primesIn 264167 265333 = primes96_8 := by
  unfold primes96_8
  exact primesIn_join_checked (a := 264167) (b := 264367) (c := 265333)
    (xs := segment96_8) (ys := primes96_9) (by decide) (by decide)
    segment96_8_eq primes96_9_eq

private def primes96_7 : List ℕ := segment96_7 ++ primes96_8

private theorem primes96_7_eq : primesIn 263967 265333 = primes96_7 := by
  unfold primes96_7
  exact primesIn_join_checked (a := 263967) (b := 264167) (c := 265333)
    (xs := segment96_7) (ys := primes96_8) (by decide) (by decide)
    segment96_7_eq primes96_8_eq

private def primes96_6 : List ℕ := segment96_6 ++ primes96_7

private theorem primes96_6_eq : primesIn 263767 265333 = primes96_6 := by
  unfold primes96_6
  exact primesIn_join_checked (a := 263767) (b := 263967) (c := 265333)
    (xs := segment96_6) (ys := primes96_7) (by decide) (by decide)
    segment96_6_eq primes96_7_eq

private def primes96_5 : List ℕ := segment96_5 ++ primes96_6

private theorem primes96_5_eq : primesIn 263567 265333 = primes96_5 := by
  unfold primes96_5
  exact primesIn_join_checked (a := 263567) (b := 263767) (c := 265333)
    (xs := segment96_5) (ys := primes96_6) (by decide) (by decide)
    segment96_5_eq primes96_6_eq

private def primes96_4 : List ℕ := segment96_4 ++ primes96_5

private theorem primes96_4_eq : primesIn 263367 265333 = primes96_4 := by
  unfold primes96_4
  exact primesIn_join_checked (a := 263367) (b := 263567) (c := 265333)
    (xs := segment96_4) (ys := primes96_5) (by decide) (by decide)
    segment96_4_eq primes96_5_eq

private def primes96_3 : List ℕ := segment96_3 ++ primes96_4

private theorem primes96_3_eq : primesIn 263167 265333 = primes96_3 := by
  unfold primes96_3
  exact primesIn_join_checked (a := 263167) (b := 263367) (c := 265333)
    (xs := segment96_3) (ys := primes96_4) (by decide) (by decide)
    segment96_3_eq primes96_4_eq

private def primes96_2 : List ℕ := segment96_2 ++ primes96_3

private theorem primes96_2_eq : primesIn 262967 265333 = primes96_2 := by
  unfold primes96_2
  exact primesIn_join_checked (a := 262967) (b := 263167) (c := 265333)
    (xs := segment96_2) (ys := primes96_3) (by decide) (by decide)
    segment96_2_eq primes96_3_eq

private def primes96_1 : List ℕ := segment96_1 ++ primes96_2

private theorem primes96_1_eq : primesIn 262767 265333 = primes96_1 := by
  unfold primes96_1
  exact primesIn_join_checked (a := 262767) (b := 262967) (c := 265333)
    (xs := segment96_1) (ys := primes96_2) (by decide) (by decide)
    segment96_1_eq primes96_2_eq

private def primes96_0 : List ℕ := segment96_0 ++ primes96_1

private theorem primes96_0_eq : primesIn 262567 265333 = primes96_0 := by
  unfold primes96_0
  exact primesIn_join_checked (a := 262567) (b := 262767) (c := 265333)
    (xs := segment96_0) (ys := primes96_1) (by decide) (by decide)
    segment96_0_eq primes96_1_eq

private def lengths96 : List ℕ := [1, 1, 1, 2, 4, 1, 2, 1, 5, 2, 1, 1, 1, 2, 3, 1, 2, 1, 1, 1, 1, 5, 4, 2, 5, 1, 1, 4, 3, 1, 1, 2, 3, 4, 2, 4, 2, 3, 2, 3, 3, 1, 3, 2, 1, 3, 2, 3, 1, 3, 6, 1, 2, 2, 2, 1, 3, 1, 4, 3, 2, 2, 2, 1, 2, 4, 1, 1, 1, 2, 1, 1, 2, 2, 2, 2, 1, 3, 1, 1, 11, 1, 3, 5, 1, 1, 3, 1, 4, 1, 1, 1, 2, 3, 5, 1, 1, 4, 4, 1]

theorem clusterBlock96 :
    VerifiedClusterBlock ⟨9400, 262567, some 262553⟩ ⟨9500, 265333, some 265313⟩ := by
  refine ⟨primes96_0, lengths96, primes96_0_eq, ?_, by decide +kernel⟩
  exact (encodedLengths_eq 9400 100 (by decide) (by decide +kernel)).trans (by decide +kernel)

private def segment97_0 : List ℕ := [265333, 265337, 265339, 265381, 265399, 265403, 265417, 265423, 265427, 265451, 265459, 265471, 265483, 265493, 265511, 265513]

private theorem segment97_0_eq : primesIn 265333 265533 = segment97_0 := by decide +kernel

private def segment97_1 : List ℕ := [265541, 265543, 265547, 265561, 265567, 265571, 265579, 265607, 265613, 265619, 265621, 265703, 265709, 265711, 265717, 265729]

private theorem segment97_1_eq : primesIn 265533 265733 = segment97_1 := by decide +kernel

private def segment97_2 : List ℕ := [265739, 265747, 265757, 265781, 265787, 265807, 265813, 265819, 265831, 265841, 265847, 265861, 265871, 265873, 265883, 265891, 265921]

private theorem segment97_2_eq : primesIn 265733 265933 = segment97_2 := by decide +kernel

private def segment97_3 : List ℕ := [265957, 265961, 265987, 266003, 266009, 266023, 266027, 266029, 266047, 266051, 266053, 266059, 266081, 266083, 266089, 266093, 266099, 266111, 266117, 266129]

private theorem segment97_3_eq : primesIn 265933 266133 = segment97_3 := by decide +kernel

private def segment97_4 : List ℕ := [266137, 266153, 266159, 266177, 266183, 266221, 266239, 266261, 266269, 266281, 266291, 266293, 266297]

private theorem segment97_4_eq : primesIn 266133 266333 = segment97_4 := by decide +kernel

private def segment97_5 : List ℕ := [266333, 266351, 266353, 266359, 266369, 266381, 266401, 266411, 266417, 266447, 266449, 266477, 266479, 266489, 266491, 266521]

private theorem segment97_5_eq : primesIn 266333 266533 = segment97_5 := by decide +kernel

private def segment97_6 : List ℕ := [266549, 266587, 266599, 266603, 266633, 266641, 266647, 266663, 266671, 266677, 266681, 266683, 266687, 266689, 266701, 266711, 266719]

private theorem segment97_6_eq : primesIn 266533 266733 = segment97_6 := by decide +kernel

private def segment97_7 : List ℕ := [266759, 266767, 266797, 266801, 266821, 266837, 266839, 266863, 266867, 266891, 266897, 266899, 266909, 266921, 266927]

private theorem segment97_7_eq : primesIn 266733 266933 = segment97_7 := by decide +kernel

private def segment97_8 : List ℕ := [266933, 266947, 266953, 266957, 266971, 266977, 266983, 266993, 266999, 267017, 267037, 267049, 267097, 267131]

private theorem segment97_8_eq : primesIn 266933 267133 = segment97_8 := by decide +kernel

private def segment97_9 : List ℕ := [267133, 267139, 267143, 267167, 267187, 267193, 267199, 267203, 267217, 267227, 267229, 267233, 267259, 267271, 267277, 267299, 267301, 267307, 267317]

private theorem segment97_9_eq : primesIn 267133 267333 = segment97_9 := by decide +kernel

private def segment97_10 : List ℕ := [267341, 267353, 267373, 267389, 267391, 267401, 267403, 267413, 267419, 267431, 267433, 267439, 267451, 267469, 267479, 267481, 267493, 267497, 267511, 267517, 267521, 267523]

private theorem segment97_10_eq : primesIn 267333 267533 = segment97_10 := by decide +kernel

private def segment97_11 : List ℕ := [267541, 267551, 267557, 267569, 267581, 267587, 267593, 267601, 267611, 267613, 267629, 267637, 267643, 267647, 267649, 267661, 267667, 267671, 267677, 267679, 267713, 267719, 267721, 267727]

private theorem segment97_11_eq : primesIn 267533 267733 = segment97_11 := by decide +kernel

private def segment97_12 : List ℕ := [267737, 267739, 267749, 267763, 267781, 267791, 267797, 267803, 267811, 267829, 267833, 267857, 267863, 267877, 267887, 267893, 267899, 267901, 267907, 267913, 267929]

private theorem segment97_12_eq : primesIn 267733 267933 = segment97_12 := by decide +kernel

private def segment97_13 : List ℕ := [267941, 267959, 267961, 268003, 268013, 268043, 268049, 268063, 268069, 268091, 268123]

private theorem segment97_13_eq : primesIn 267933 268133 = segment97_13 := by decide +kernel

private def segment97_14 : List ℕ := [268133, 268153, 268171, 268189, 268199, 268207, 268211, 268237, 268253, 268267, 268271, 268283, 268291, 268297]

private theorem segment97_14_eq : primesIn 268133 268333 = segment97_14 := by decide +kernel

private def segment97_15 : List ℕ := []

private theorem segment97_15_eq : primesIn 268333 268343 = segment97_15 := by decide +kernel

private def primes97_15 : List ℕ := segment97_15

private theorem primes97_15_eq : primesIn 268333 268343 = primes97_15 :=
  segment97_15_eq

private def primes97_14 : List ℕ := segment97_14 ++ primes97_15

private theorem primes97_14_eq : primesIn 268133 268343 = primes97_14 := by
  unfold primes97_14
  exact primesIn_join_checked (a := 268133) (b := 268333) (c := 268343)
    (xs := segment97_14) (ys := primes97_15) (by decide) (by decide)
    segment97_14_eq primes97_15_eq

private def primes97_13 : List ℕ := segment97_13 ++ primes97_14

private theorem primes97_13_eq : primesIn 267933 268343 = primes97_13 := by
  unfold primes97_13
  exact primesIn_join_checked (a := 267933) (b := 268133) (c := 268343)
    (xs := segment97_13) (ys := primes97_14) (by decide) (by decide)
    segment97_13_eq primes97_14_eq

private def primes97_12 : List ℕ := segment97_12 ++ primes97_13

private theorem primes97_12_eq : primesIn 267733 268343 = primes97_12 := by
  unfold primes97_12
  exact primesIn_join_checked (a := 267733) (b := 267933) (c := 268343)
    (xs := segment97_12) (ys := primes97_13) (by decide) (by decide)
    segment97_12_eq primes97_13_eq

private def primes97_11 : List ℕ := segment97_11 ++ primes97_12

private theorem primes97_11_eq : primesIn 267533 268343 = primes97_11 := by
  unfold primes97_11
  exact primesIn_join_checked (a := 267533) (b := 267733) (c := 268343)
    (xs := segment97_11) (ys := primes97_12) (by decide) (by decide)
    segment97_11_eq primes97_12_eq

private def primes97_10 : List ℕ := segment97_10 ++ primes97_11

private theorem primes97_10_eq : primesIn 267333 268343 = primes97_10 := by
  unfold primes97_10
  exact primesIn_join_checked (a := 267333) (b := 267533) (c := 268343)
    (xs := segment97_10) (ys := primes97_11) (by decide) (by decide)
    segment97_10_eq primes97_11_eq

private def primes97_9 : List ℕ := segment97_9 ++ primes97_10

private theorem primes97_9_eq : primesIn 267133 268343 = primes97_9 := by
  unfold primes97_9
  exact primesIn_join_checked (a := 267133) (b := 267333) (c := 268343)
    (xs := segment97_9) (ys := primes97_10) (by decide) (by decide)
    segment97_9_eq primes97_10_eq

private def primes97_8 : List ℕ := segment97_8 ++ primes97_9

private theorem primes97_8_eq : primesIn 266933 268343 = primes97_8 := by
  unfold primes97_8
  exact primesIn_join_checked (a := 266933) (b := 267133) (c := 268343)
    (xs := segment97_8) (ys := primes97_9) (by decide) (by decide)
    segment97_8_eq primes97_9_eq

private def primes97_7 : List ℕ := segment97_7 ++ primes97_8

private theorem primes97_7_eq : primesIn 266733 268343 = primes97_7 := by
  unfold primes97_7
  exact primesIn_join_checked (a := 266733) (b := 266933) (c := 268343)
    (xs := segment97_7) (ys := primes97_8) (by decide) (by decide)
    segment97_7_eq primes97_8_eq

private def primes97_6 : List ℕ := segment97_6 ++ primes97_7

private theorem primes97_6_eq : primesIn 266533 268343 = primes97_6 := by
  unfold primes97_6
  exact primesIn_join_checked (a := 266533) (b := 266733) (c := 268343)
    (xs := segment97_6) (ys := primes97_7) (by decide) (by decide)
    segment97_6_eq primes97_7_eq

private def primes97_5 : List ℕ := segment97_5 ++ primes97_6

private theorem primes97_5_eq : primesIn 266333 268343 = primes97_5 := by
  unfold primes97_5
  exact primesIn_join_checked (a := 266333) (b := 266533) (c := 268343)
    (xs := segment97_5) (ys := primes97_6) (by decide) (by decide)
    segment97_5_eq primes97_6_eq

private def primes97_4 : List ℕ := segment97_4 ++ primes97_5

private theorem primes97_4_eq : primesIn 266133 268343 = primes97_4 := by
  unfold primes97_4
  exact primesIn_join_checked (a := 266133) (b := 266333) (c := 268343)
    (xs := segment97_4) (ys := primes97_5) (by decide) (by decide)
    segment97_4_eq primes97_5_eq

private def primes97_3 : List ℕ := segment97_3 ++ primes97_4

private theorem primes97_3_eq : primesIn 265933 268343 = primes97_3 := by
  unfold primes97_3
  exact primesIn_join_checked (a := 265933) (b := 266133) (c := 268343)
    (xs := segment97_3) (ys := primes97_4) (by decide) (by decide)
    segment97_3_eq primes97_4_eq

private def primes97_2 : List ℕ := segment97_2 ++ primes97_3

private theorem primes97_2_eq : primesIn 265733 268343 = primes97_2 := by
  unfold primes97_2
  exact primesIn_join_checked (a := 265733) (b := 265933) (c := 268343)
    (xs := segment97_2) (ys := primes97_3) (by decide) (by decide)
    segment97_2_eq primes97_3_eq

private def primes97_1 : List ℕ := segment97_1 ++ primes97_2

private theorem primes97_1_eq : primesIn 265533 268343 = primes97_1 := by
  unfold primes97_1
  exact primesIn_join_checked (a := 265533) (b := 265733) (c := 268343)
    (xs := segment97_1) (ys := primes97_2) (by decide) (by decide)
    segment97_1_eq primes97_2_eq

private def primes97_0 : List ℕ := segment97_0 ++ primes97_1

private theorem primes97_0_eq : primesIn 265333 268343 = primes97_0 := by
  unfold primes97_0
  exact primesIn_join_checked (a := 265333) (b := 265533) (c := 268343)
    (xs := segment97_0) (ys := primes97_1) (by decide) (by decide)
    segment97_0_eq primes97_1_eq

private def lengths97 : List ℕ := [3, 1, 2, 3, 2, 1, 2, 2, 3, 4, 4, 4, 4, 2, 3, 3, 5, 1, 2, 1, 2, 3, 4, 5, 2, 2, 2, 2, 1, 1, 2, 4, 1, 4, 1, 3, 2, 4, 1, 1, 1, 2, 3, 7, 3, 2, 2, 1, 2, 2, 4, 3, 3, 5, 1, 1, 1, 1, 4, 1, 4, 4, 1, 2, 4, 1, 1, 1, 6, 3, 1, 3, 2, 4, 3, 1, 6, 5, 5, 7, 1, 5, 2, 2, 7, 1, 1, 2, 2, 2, 2, 1, 2, 1, 1, 4, 1, 1, 2, 3]

theorem clusterBlock97 :
    VerifiedClusterBlock ⟨9500, 265333, some 265313⟩ ⟨9600, 268343, some 268297⟩ := by
  refine ⟨primes97_0, lengths97, primes97_0_eq, ?_, by decide +kernel⟩
  exact (encodedLengths_eq 9500 100 (by decide) (by decide +kernel)).trans (by decide +kernel)

private def segment98_0 : List ℕ := [268343, 268403, 268439, 268459, 268487, 268493, 268501, 268507, 268517, 268519, 268529, 268531, 268537]

private theorem segment98_0_eq : primesIn 268343 268543 = segment98_0 := by decide +kernel

private def segment98_1 : List ℕ := [268547, 268573, 268607, 268613, 268637, 268643, 268661, 268693, 268721, 268729, 268733]

private theorem segment98_1_eq : primesIn 268543 268743 = segment98_1 := by decide +kernel

private def segment98_2 : List ℕ := [268747, 268757, 268759, 268771, 268777, 268781, 268783, 268789, 268811, 268813, 268817, 268819, 268823, 268841, 268843, 268861, 268883, 268897, 268909, 268913, 268921, 268927, 268937]

private theorem segment98_2_eq : primesIn 268743 268943 = segment98_2 := by decide +kernel

private def segment98_3 : List ℕ := [268969, 268973, 268979, 268993, 268997, 268999, 269023, 269029, 269039, 269041, 269057, 269063, 269069, 269089, 269117, 269131, 269141]

private theorem segment98_3_eq : primesIn 268943 269143 = segment98_3 := by decide +kernel

private def segment98_4 : List ℕ := [269167, 269177, 269179, 269183, 269189, 269201, 269209, 269219, 269221, 269231, 269237, 269251, 269257, 269281, 269317, 269327, 269333, 269341]

private theorem segment98_4_eq : primesIn 269143 269343 = segment98_4 := by decide +kernel

private def segment98_5 : List ℕ := [269351, 269377, 269383, 269387, 269389, 269393, 269413, 269419, 269429, 269431, 269441, 269461, 269473, 269513, 269519, 269527, 269539]

private theorem segment98_5_eq : primesIn 269343 269543 = segment98_5 := by decide +kernel

private def segment98_6 : List ℕ := [269543, 269561, 269573, 269579, 269597, 269617, 269623, 269641, 269651, 269663, 269683, 269701, 269713, 269719, 269723, 269741]

private theorem segment98_6_eq : primesIn 269543 269743 = segment98_6 := by decide +kernel

private def segment98_7 : List ℕ := [269749, 269761, 269779, 269783, 269791, 269851, 269879, 269887, 269891, 269897, 269923, 269939]

private theorem segment98_7_eq : primesIn 269743 269943 = segment98_7 := by decide +kernel

private def segment98_8 : List ℕ := [269947, 269953, 269981, 269987, 270001, 270029, 270031, 270037, 270059, 270071, 270073, 270097, 270121, 270131, 270133]

private theorem segment98_8_eq : primesIn 269943 270143 = segment98_8 := by decide +kernel

private def segment98_9 : List ℕ := [270143, 270157, 270163, 270167, 270191, 270209, 270217, 270223, 270229, 270239, 270241, 270269, 270271, 270287, 270299, 270307, 270311, 270323, 270329, 270337]

private theorem segment98_9_eq : primesIn 270143 270343 = segment98_9 := by decide +kernel

private def segment98_10 : List ℕ := [270343, 270371, 270379, 270407, 270421, 270437, 270443, 270451, 270461, 270463, 270493, 270509, 270527, 270539]

private theorem segment98_10_eq : primesIn 270343 270543 = segment98_10 := by decide +kernel

private def segment98_11 : List ℕ := [270547, 270551, 270553, 270563, 270577, 270583, 270587, 270593, 270601, 270619, 270631, 270653, 270659, 270667, 270679, 270689, 270701, 270709, 270719, 270737]

private theorem segment98_11_eq : primesIn 270543 270743 = segment98_11 := by decide +kernel

private def segment98_12 : List ℕ := [270749, 270761, 270763, 270791, 270797, 270799, 270821, 270833, 270841, 270859, 270899, 270913, 270923, 270931, 270937]

private theorem segment98_12_eq : primesIn 270743 270943 = segment98_12 := by decide +kernel

private def segment98_13 : List ℕ := [270953, 270961, 270967, 270973, 271003, 271013, 271021, 271027, 271043, 271057, 271067, 271079, 271097, 271109, 271127, 271129]

private theorem segment98_13_eq : primesIn 270943 271143 = segment98_13 := by decide +kernel

private def segment98_14 : List ℕ := [271163, 271169, 271177, 271181, 271211, 271217]

private theorem segment98_14_eq : primesIn 271143 271231 = segment98_14 := by decide +kernel

private def primes98_14 : List ℕ := segment98_14

private theorem primes98_14_eq : primesIn 271143 271231 = primes98_14 :=
  segment98_14_eq

private def primes98_13 : List ℕ := segment98_13 ++ primes98_14

private theorem primes98_13_eq : primesIn 270943 271231 = primes98_13 := by
  unfold primes98_13
  exact primesIn_join_checked (a := 270943) (b := 271143) (c := 271231)
    (xs := segment98_13) (ys := primes98_14) (by decide) (by decide)
    segment98_13_eq primes98_14_eq

private def primes98_12 : List ℕ := segment98_12 ++ primes98_13

private theorem primes98_12_eq : primesIn 270743 271231 = primes98_12 := by
  unfold primes98_12
  exact primesIn_join_checked (a := 270743) (b := 270943) (c := 271231)
    (xs := segment98_12) (ys := primes98_13) (by decide) (by decide)
    segment98_12_eq primes98_13_eq

private def primes98_11 : List ℕ := segment98_11 ++ primes98_12

private theorem primes98_11_eq : primesIn 270543 271231 = primes98_11 := by
  unfold primes98_11
  exact primesIn_join_checked (a := 270543) (b := 270743) (c := 271231)
    (xs := segment98_11) (ys := primes98_12) (by decide) (by decide)
    segment98_11_eq primes98_12_eq

private def primes98_10 : List ℕ := segment98_10 ++ primes98_11

private theorem primes98_10_eq : primesIn 270343 271231 = primes98_10 := by
  unfold primes98_10
  exact primesIn_join_checked (a := 270343) (b := 270543) (c := 271231)
    (xs := segment98_10) (ys := primes98_11) (by decide) (by decide)
    segment98_10_eq primes98_11_eq

private def primes98_9 : List ℕ := segment98_9 ++ primes98_10

private theorem primes98_9_eq : primesIn 270143 271231 = primes98_9 := by
  unfold primes98_9
  exact primesIn_join_checked (a := 270143) (b := 270343) (c := 271231)
    (xs := segment98_9) (ys := primes98_10) (by decide) (by decide)
    segment98_9_eq primes98_10_eq

private def primes98_8 : List ℕ := segment98_8 ++ primes98_9

private theorem primes98_8_eq : primesIn 269943 271231 = primes98_8 := by
  unfold primes98_8
  exact primesIn_join_checked (a := 269943) (b := 270143) (c := 271231)
    (xs := segment98_8) (ys := primes98_9) (by decide) (by decide)
    segment98_8_eq primes98_9_eq

private def primes98_7 : List ℕ := segment98_7 ++ primes98_8

private theorem primes98_7_eq : primesIn 269743 271231 = primes98_7 := by
  unfold primes98_7
  exact primesIn_join_checked (a := 269743) (b := 269943) (c := 271231)
    (xs := segment98_7) (ys := primes98_8) (by decide) (by decide)
    segment98_7_eq primes98_8_eq

private def primes98_6 : List ℕ := segment98_6 ++ primes98_7

private theorem primes98_6_eq : primesIn 269543 271231 = primes98_6 := by
  unfold primes98_6
  exact primesIn_join_checked (a := 269543) (b := 269743) (c := 271231)
    (xs := segment98_6) (ys := primes98_7) (by decide) (by decide)
    segment98_6_eq primes98_7_eq

private def primes98_5 : List ℕ := segment98_5 ++ primes98_6

private theorem primes98_5_eq : primesIn 269343 271231 = primes98_5 := by
  unfold primes98_5
  exact primesIn_join_checked (a := 269343) (b := 269543) (c := 271231)
    (xs := segment98_5) (ys := primes98_6) (by decide) (by decide)
    segment98_5_eq primes98_6_eq

private def primes98_4 : List ℕ := segment98_4 ++ primes98_5

private theorem primes98_4_eq : primesIn 269143 271231 = primes98_4 := by
  unfold primes98_4
  exact primesIn_join_checked (a := 269143) (b := 269343) (c := 271231)
    (xs := segment98_4) (ys := primes98_5) (by decide) (by decide)
    segment98_4_eq primes98_5_eq

private def primes98_3 : List ℕ := segment98_3 ++ primes98_4

private theorem primes98_3_eq : primesIn 268943 271231 = primes98_3 := by
  unfold primes98_3
  exact primesIn_join_checked (a := 268943) (b := 269143) (c := 271231)
    (xs := segment98_3) (ys := primes98_4) (by decide) (by decide)
    segment98_3_eq primes98_4_eq

private def primes98_2 : List ℕ := segment98_2 ++ primes98_3

private theorem primes98_2_eq : primesIn 268743 271231 = primes98_2 := by
  unfold primes98_2
  exact primesIn_join_checked (a := 268743) (b := 268943) (c := 271231)
    (xs := segment98_2) (ys := primes98_3) (by decide) (by decide)
    segment98_2_eq primes98_3_eq

private def primes98_1 : List ℕ := segment98_1 ++ primes98_2

private theorem primes98_1_eq : primesIn 268543 271231 = primes98_1 := by
  unfold primes98_1
  exact primesIn_join_checked (a := 268543) (b := 268743) (c := 271231)
    (xs := segment98_1) (ys := primes98_2) (by decide) (by decide)
    segment98_1_eq primes98_2_eq

private def primes98_0 : List ℕ := segment98_0 ++ primes98_1

private theorem primes98_0_eq : primesIn 268343 271231 = primes98_0 := by
  unfold primes98_0
  exact primesIn_join_checked (a := 268343) (b := 268543) (c := 271231)
    (xs := segment98_0) (ys := primes98_1) (by decide) (by decide)
    segment98_0_eq primes98_1_eq

private def lengths98 : List ℕ := [1, 1, 1, 1, 10, 1, 2, 2, 1, 1, 3, 3, 5, 5, 2, 1, 1, 1, 5, 3, 3, 4, 3, 1, 1, 2, 5, 6, 2, 1, 5, 5, 5, 1, 1, 3, 2, 1, 2, 1, 2, 2, 1, 1, 1, 3, 2, 1, 3, 1, 4, 1, 3, 2, 1, 3, 1, 2, 1, 4, 3, 1, 6, 2, 1, 3, 4, 2, 1, 1, 5, 1, 1, 1, 5, 5, 1, 1, 3, 2, 3, 1, 1, 2, 3, 1, 2, 1, 1, 4, 4, 4, 1, 2, 1, 1, 1, 2, 4, 2]

theorem clusterBlock98 :
    VerifiedClusterBlock ⟨9600, 268343, some 268297⟩ ⟨9700, 271231, some 271217⟩ := by
  refine ⟨primes98_0, lengths98, primes98_0_eq, ?_, by decide +kernel⟩
  exact (encodedLengths_eq 9600 100 (by decide) (by decide +kernel)).trans (by decide +kernel)

private def segment99_0 : List ℕ := [271231, 271241, 271253, 271261, 271273, 271277, 271279, 271289, 271333, 271351, 271357, 271363, 271367, 271393, 271409, 271429]

private theorem segment99_0_eq : primesIn 271231 271431 = segment99_0 := by decide +kernel

private def segment99_1 : List ℕ := [271451, 271463, 271471, 271483, 271489, 271499, 271501, 271517, 271549, 271553, 271571, 271573, 271597, 271603, 271619]

private theorem segment99_1_eq : primesIn 271431 271631 = segment99_1 := by decide +kernel

private def segment99_2 : List ℕ := [271637, 271639, 271651, 271657, 271693, 271703, 271723, 271729, 271753, 271769, 271771, 271787, 271807, 271811, 271829]

private theorem segment99_2_eq : primesIn 271631 271831 = segment99_2 := by decide +kernel

private def segment99_3 : List ℕ := [271841, 271849, 271853, 271861, 271867, 271879, 271897, 271903, 271919, 271927, 271939, 271967, 271969, 271981, 272003, 272009, 272011, 272029]

private theorem segment99_3_eq : primesIn 271831 272031 = segment99_3 := by decide +kernel

private def segment99_4 : List ℕ := [272039, 272053, 272059, 272093, 272131, 272141, 272171, 272179, 272183, 272189, 272191, 272201, 272203, 272227]

private theorem segment99_4_eq : primesIn 272031 272231 = segment99_4 := by decide +kernel

private def segment99_5 : List ℕ := [272231, 272249, 272257, 272263, 272267, 272269, 272287, 272299, 272317, 272329, 272333, 272341, 272347, 272351, 272353, 272359, 272369, 272381, 272383, 272399, 272407, 272411, 272417, 272423]

private theorem segment99_5_eq : primesIn 272231 272431 = segment99_5 := by decide +kernel

private def segment99_6 : List ℕ := [272449, 272453, 272477, 272507, 272533, 272537, 272539, 272549, 272563, 272567, 272581, 272603, 272621]

private theorem segment99_6_eq : primesIn 272431 272631 = segment99_6 := by decide +kernel

private def segment99_7 : List ℕ := [272651, 272659, 272683, 272693, 272717, 272719, 272737, 272759, 272761, 272771, 272777, 272807, 272809, 272813]

private theorem segment99_7_eq : primesIn 272631 272831 = segment99_7 := by decide +kernel

private def segment99_8 : List ℕ := [272863, 272879, 272887, 272903, 272911, 272917, 272927, 272933, 272959, 272971, 272981, 272983, 272989, 272999, 273001, 273029]

private theorem segment99_8_eq : primesIn 272831 273031 = segment99_8 := by decide +kernel

private def segment99_9 : List ℕ := [273043, 273047, 273059, 273061, 273067, 273073, 273083, 273107, 273113, 273127, 273131, 273149, 273157, 273181, 273187, 273193]

private theorem segment99_9_eq : primesIn 273031 273231 = segment99_9 := by decide +kernel

private def segment99_10 : List ℕ := [273233, 273253, 273269, 273271, 273281, 273283, 273289, 273311, 273313, 273323, 273349, 273359, 273367]

private theorem segment99_10_eq : primesIn 273231 273431 = segment99_10 := by decide +kernel

private def segment99_11 : List ℕ := [273433, 273457, 273473, 273503, 273517, 273521, 273527, 273551, 273569, 273601, 273613, 273617, 273629]

private theorem segment99_11_eq : primesIn 273431 273631 = segment99_11 := by decide +kernel

private def segment99_12 : List ℕ := [273641, 273643, 273653, 273697, 273709, 273719, 273727, 273739, 273773, 273787, 273797, 273803, 273821, 273827]

private theorem segment99_12_eq : primesIn 273631 273831 = segment99_12 := by decide +kernel

private def segment99_13 : List ℕ := [273857, 273881, 273899, 273901, 273913, 273919, 273929, 273941, 273943, 273967, 273971, 273979]

private theorem segment99_13_eq : primesIn 273831 273997 = segment99_13 := by decide +kernel

private def primes99_13 : List ℕ := segment99_13

private theorem primes99_13_eq : primesIn 273831 273997 = primes99_13 :=
  segment99_13_eq

private def primes99_12 : List ℕ := segment99_12 ++ primes99_13

private theorem primes99_12_eq : primesIn 273631 273997 = primes99_12 := by
  unfold primes99_12
  exact primesIn_join_checked (a := 273631) (b := 273831) (c := 273997)
    (xs := segment99_12) (ys := primes99_13) (by decide) (by decide)
    segment99_12_eq primes99_13_eq

private def primes99_11 : List ℕ := segment99_11 ++ primes99_12

private theorem primes99_11_eq : primesIn 273431 273997 = primes99_11 := by
  unfold primes99_11
  exact primesIn_join_checked (a := 273431) (b := 273631) (c := 273997)
    (xs := segment99_11) (ys := primes99_12) (by decide) (by decide)
    segment99_11_eq primes99_12_eq

private def primes99_10 : List ℕ := segment99_10 ++ primes99_11

private theorem primes99_10_eq : primesIn 273231 273997 = primes99_10 := by
  unfold primes99_10
  exact primesIn_join_checked (a := 273231) (b := 273431) (c := 273997)
    (xs := segment99_10) (ys := primes99_11) (by decide) (by decide)
    segment99_10_eq primes99_11_eq

private def primes99_9 : List ℕ := segment99_9 ++ primes99_10

private theorem primes99_9_eq : primesIn 273031 273997 = primes99_9 := by
  unfold primes99_9
  exact primesIn_join_checked (a := 273031) (b := 273231) (c := 273997)
    (xs := segment99_9) (ys := primes99_10) (by decide) (by decide)
    segment99_9_eq primes99_10_eq

private def primes99_8 : List ℕ := segment99_8 ++ primes99_9

private theorem primes99_8_eq : primesIn 272831 273997 = primes99_8 := by
  unfold primes99_8
  exact primesIn_join_checked (a := 272831) (b := 273031) (c := 273997)
    (xs := segment99_8) (ys := primes99_9) (by decide) (by decide)
    segment99_8_eq primes99_9_eq

private def primes99_7 : List ℕ := segment99_7 ++ primes99_8

private theorem primes99_7_eq : primesIn 272631 273997 = primes99_7 := by
  unfold primes99_7
  exact primesIn_join_checked (a := 272631) (b := 272831) (c := 273997)
    (xs := segment99_7) (ys := primes99_8) (by decide) (by decide)
    segment99_7_eq primes99_8_eq

private def primes99_6 : List ℕ := segment99_6 ++ primes99_7

private theorem primes99_6_eq : primesIn 272431 273997 = primes99_6 := by
  unfold primes99_6
  exact primesIn_join_checked (a := 272431) (b := 272631) (c := 273997)
    (xs := segment99_6) (ys := primes99_7) (by decide) (by decide)
    segment99_6_eq primes99_7_eq

private def primes99_5 : List ℕ := segment99_5 ++ primes99_6

private theorem primes99_5_eq : primesIn 272231 273997 = primes99_5 := by
  unfold primes99_5
  exact primesIn_join_checked (a := 272231) (b := 272431) (c := 273997)
    (xs := segment99_5) (ys := primes99_6) (by decide) (by decide)
    segment99_5_eq primes99_6_eq

private def primes99_4 : List ℕ := segment99_4 ++ primes99_5

private theorem primes99_4_eq : primesIn 272031 273997 = primes99_4 := by
  unfold primes99_4
  exact primesIn_join_checked (a := 272031) (b := 272231) (c := 273997)
    (xs := segment99_4) (ys := primes99_5) (by decide) (by decide)
    segment99_4_eq primes99_5_eq

private def primes99_3 : List ℕ := segment99_3 ++ primes99_4

private theorem primes99_3_eq : primesIn 271831 273997 = primes99_3 := by
  unfold primes99_3
  exact primesIn_join_checked (a := 271831) (b := 272031) (c := 273997)
    (xs := segment99_3) (ys := primes99_4) (by decide) (by decide)
    segment99_3_eq primes99_4_eq

private def primes99_2 : List ℕ := segment99_2 ++ primes99_3

private theorem primes99_2_eq : primesIn 271631 273997 = primes99_2 := by
  unfold primes99_2
  exact primesIn_join_checked (a := 271631) (b := 271831) (c := 273997)
    (xs := segment99_2) (ys := primes99_3) (by decide) (by decide)
    segment99_2_eq primes99_3_eq

private def primes99_1 : List ℕ := segment99_1 ++ primes99_2

private theorem primes99_1_eq : primesIn 271431 273997 = primes99_1 := by
  unfold primes99_1
  exact primesIn_join_checked (a := 271431) (b := 271631) (c := 273997)
    (xs := segment99_1) (ys := primes99_2) (by decide) (by decide)
    segment99_1_eq primes99_2_eq

private def primes99_0 : List ℕ := segment99_0 ++ primes99_1

private theorem primes99_0_eq : primesIn 271231 273997 = primes99_0 := by
  unfold primes99_0
  exact primesIn_join_checked (a := 271231) (b := 271431) (c := 273997)
    (xs := segment99_0) (ys := primes99_1) (by decide) (by decide)
    segment99_0_eq primes99_1_eq

private def lengths99 : List ℕ := [2, 2, 4, 1, 4, 1, 1, 1, 1, 2, 4, 1, 2, 2, 2, 1, 2, 2, 2, 2, 1, 2, 1, 2, 1, 5, 1, 2, 2, 1, 2, 1, 3, 2, 2, 1, 2, 7, 2, 5, 1, 1, 1, 8, 2, 5, 2, 1, 1, 4, 2, 1, 1, 1, 2, 2, 2, 1, 4, 3, 1, 2, 5, 1, 6, 1, 2, 5, 2, 2, 2, 3, 1, 1, 5, 3, 3, 1, 1, 1, 1, 3, 1, 1, 1, 2, 1, 3, 1, 3, 1, 1, 3, 2, 1, 1, 2, 3, 2, 3]

theorem clusterBlock99 :
    VerifiedClusterBlock ⟨9700, 271231, some 271217⟩ ⟨9800, 273997, some 273979⟩ := by
  refine ⟨primes99_0, lengths99, primes99_0_eq, ?_, by decide +kernel⟩
  exact (encodedLengths_eq 9700 100 (by decide) (by decide +kernel)).trans (by decide +kernel)
