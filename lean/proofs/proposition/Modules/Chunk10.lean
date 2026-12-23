import Blocks

private def segment50_0 : List ℕ := [135367, 135389, 135391, 135403, 135409, 135427, 135431, 135433, 135449, 135461, 135463, 135467, 135469, 135479, 135497, 135511, 135533, 135559]

private theorem segment50_0_eq : primesIn 135367 135567 = segment50_0 := by decide +kernel

private def segment50_1 : List ℕ := [135571, 135581, 135589, 135593, 135599, 135601, 135607, 135613, 135617, 135623, 135637, 135647, 135649, 135661, 135671, 135697, 135701, 135719, 135721, 135727, 135731, 135743, 135757]

private theorem segment50_1_eq : primesIn 135567 135767 = segment50_1 := by decide +kernel

private def segment50_2 : List ℕ := [135781, 135787, 135799, 135829, 135841, 135851, 135859, 135887, 135893, 135899, 135911, 135913, 135929, 135937]

private theorem segment50_2_eq : primesIn 135767 135967 = segment50_2 := by decide +kernel

private def segment50_3 : List ℕ := [135977, 135979, 136013, 136027, 136033, 136043, 136057, 136067, 136069, 136093, 136099, 136111, 136133, 136139, 136163]

private theorem segment50_3_eq : primesIn 135967 136167 = segment50_3 := by decide +kernel

private def segment50_4 : List ℕ := [136177, 136189, 136193, 136207, 136217, 136223, 136237, 136247, 136261, 136273, 136277, 136303, 136309, 136319, 136327, 136333, 136337, 136343, 136351, 136361]

private theorem segment50_4_eq : primesIn 136167 136367 = segment50_4 := by decide +kernel

private def segment50_5 : List ℕ := [136373, 136379, 136393, 136397, 136399, 136403, 136417, 136421, 136429, 136447, 136453, 136463, 136471, 136481, 136483, 136501, 136511, 136519, 136523, 136531, 136537, 136541, 136547, 136559]

private theorem segment50_5_eq : primesIn 136367 136567 = segment50_5 := by decide +kernel

private def segment50_6 : List ℕ := [136573, 136601, 136603, 136607, 136621, 136649, 136651, 136657, 136691, 136693, 136709, 136711, 136727, 136733, 136739, 136751, 136753]

private theorem segment50_6_eq : primesIn 136567 136767 = segment50_6 := by decide +kernel

private def segment50_7 : List ℕ := [136769, 136777, 136811, 136813, 136841, 136849, 136859, 136861, 136879, 136883, 136889, 136897, 136943, 136949, 136951, 136963]

private theorem segment50_7_eq : primesIn 136767 136967 = segment50_7 := by decide +kernel

private def segment50_8 : List ℕ := [136973, 136979, 136987, 136991, 136993, 136999, 137029, 137077, 137087, 137089, 137117, 137119, 137131, 137143, 137147, 137153]

private theorem segment50_8_eq : primesIn 136967 137167 = segment50_8 := by decide +kernel

private def segment50_9 : List ℕ := [137177, 137183, 137191, 137197, 137201, 137209, 137219, 137239, 137251, 137273, 137279, 137303, 137321, 137339, 137341, 137353, 137359, 137363]

private theorem segment50_9_eq : primesIn 137167 137367 = segment50_9 := by decide +kernel

private def segment50_10 : List ℕ := [137369, 137383, 137387, 137393, 137399, 137413, 137437, 137443, 137447, 137453, 137477, 137483, 137491, 137507, 137519, 137537]

private theorem segment50_10_eq : primesIn 137367 137567 = segment50_10 := by decide +kernel

private def segment50_11 : List ℕ := [137567, 137573, 137587, 137593, 137597, 137623, 137633, 137639, 137653, 137659, 137699, 137707, 137713, 137723, 137737, 137743]

private theorem segment50_11_eq : primesIn 137567 137767 = segment50_11 := by decide +kernel

private def segment50_12 : List ℕ := [137771, 137777, 137791, 137803, 137827, 137831, 137849, 137867, 137869, 137873, 137909, 137911, 137927, 137933, 137941, 137947, 137957]

private theorem segment50_12_eq : primesIn 137767 137967 = segment50_12 := by decide +kernel

private def segment50_13 : List ℕ := [137983, 137993, 137999, 138007, 138041, 138053, 138059, 138071, 138077, 138079, 138101, 138107, 138113, 138139, 138143, 138157, 138163]

private theorem segment50_13_eq : primesIn 137967 138167 = segment50_13 := by decide +kernel

private def segment50_14 : List ℕ := []

private theorem segment50_14_eq : primesIn 138167 138179 = segment50_14 := by decide +kernel

private def primes50_14 : List ℕ := segment50_14

private theorem primes50_14_eq : primesIn 138167 138179 = primes50_14 :=
  segment50_14_eq

private def primes50_13 : List ℕ := segment50_13 ++ primes50_14

private theorem primes50_13_eq : primesIn 137967 138179 = primes50_13 := by
  unfold primes50_13
  exact primesIn_join_checked (a := 137967) (b := 138167) (c := 138179)
    (xs := segment50_13) (ys := primes50_14) (by decide) (by decide)
    segment50_13_eq primes50_14_eq

private def primes50_12 : List ℕ := segment50_12 ++ primes50_13

private theorem primes50_12_eq : primesIn 137767 138179 = primes50_12 := by
  unfold primes50_12
  exact primesIn_join_checked (a := 137767) (b := 137967) (c := 138179)
    (xs := segment50_12) (ys := primes50_13) (by decide) (by decide)
    segment50_12_eq primes50_13_eq

private def primes50_11 : List ℕ := segment50_11 ++ primes50_12

private theorem primes50_11_eq : primesIn 137567 138179 = primes50_11 := by
  unfold primes50_11
  exact primesIn_join_checked (a := 137567) (b := 137767) (c := 138179)
    (xs := segment50_11) (ys := primes50_12) (by decide) (by decide)
    segment50_11_eq primes50_12_eq

private def primes50_10 : List ℕ := segment50_10 ++ primes50_11

private theorem primes50_10_eq : primesIn 137367 138179 = primes50_10 := by
  unfold primes50_10
  exact primesIn_join_checked (a := 137367) (b := 137567) (c := 138179)
    (xs := segment50_10) (ys := primes50_11) (by decide) (by decide)
    segment50_10_eq primes50_11_eq

private def primes50_9 : List ℕ := segment50_9 ++ primes50_10

private theorem primes50_9_eq : primesIn 137167 138179 = primes50_9 := by
  unfold primes50_9
  exact primesIn_join_checked (a := 137167) (b := 137367) (c := 138179)
    (xs := segment50_9) (ys := primes50_10) (by decide) (by decide)
    segment50_9_eq primes50_10_eq

private def primes50_8 : List ℕ := segment50_8 ++ primes50_9

private theorem primes50_8_eq : primesIn 136967 138179 = primes50_8 := by
  unfold primes50_8
  exact primesIn_join_checked (a := 136967) (b := 137167) (c := 138179)
    (xs := segment50_8) (ys := primes50_9) (by decide) (by decide)
    segment50_8_eq primes50_9_eq

private def primes50_7 : List ℕ := segment50_7 ++ primes50_8

private theorem primes50_7_eq : primesIn 136767 138179 = primes50_7 := by
  unfold primes50_7
  exact primesIn_join_checked (a := 136767) (b := 136967) (c := 138179)
    (xs := segment50_7) (ys := primes50_8) (by decide) (by decide)
    segment50_7_eq primes50_8_eq

private def primes50_6 : List ℕ := segment50_6 ++ primes50_7

private theorem primes50_6_eq : primesIn 136567 138179 = primes50_6 := by
  unfold primes50_6
  exact primesIn_join_checked (a := 136567) (b := 136767) (c := 138179)
    (xs := segment50_6) (ys := primes50_7) (by decide) (by decide)
    segment50_6_eq primes50_7_eq

private def primes50_5 : List ℕ := segment50_5 ++ primes50_6

private theorem primes50_5_eq : primesIn 136367 138179 = primes50_5 := by
  unfold primes50_5
  exact primesIn_join_checked (a := 136367) (b := 136567) (c := 138179)
    (xs := segment50_5) (ys := primes50_6) (by decide) (by decide)
    segment50_5_eq primes50_6_eq

private def primes50_4 : List ℕ := segment50_4 ++ primes50_5

private theorem primes50_4_eq : primesIn 136167 138179 = primes50_4 := by
  unfold primes50_4
  exact primesIn_join_checked (a := 136167) (b := 136367) (c := 138179)
    (xs := segment50_4) (ys := primes50_5) (by decide) (by decide)
    segment50_4_eq primes50_5_eq

private def primes50_3 : List ℕ := segment50_3 ++ primes50_4

private theorem primes50_3_eq : primesIn 135967 138179 = primes50_3 := by
  unfold primes50_3
  exact primesIn_join_checked (a := 135967) (b := 136167) (c := 138179)
    (xs := segment50_3) (ys := primes50_4) (by decide) (by decide)
    segment50_3_eq primes50_4_eq

private def primes50_2 : List ℕ := segment50_2 ++ primes50_3

private theorem primes50_2_eq : primesIn 135767 138179 = primes50_2 := by
  unfold primes50_2
  exact primesIn_join_checked (a := 135767) (b := 135967) (c := 138179)
    (xs := segment50_2) (ys := primes50_3) (by decide) (by decide)
    segment50_2_eq primes50_3_eq

private def primes50_1 : List ℕ := segment50_1 ++ primes50_2

private theorem primes50_1_eq : primesIn 135567 138179 = primes50_1 := by
  unfold primes50_1
  exact primesIn_join_checked (a := 135567) (b := 135767) (c := 138179)
    (xs := segment50_1) (ys := primes50_2) (by decide) (by decide)
    segment50_1_eq primes50_2_eq

private def primes50_0 : List ℕ := segment50_0 ++ primes50_1

private theorem primes50_0_eq : primesIn 135367 138179 = primes50_0 := by
  unfold primes50_0
  exact primesIn_join_checked (a := 135367) (b := 135567) (c := 138179)
    (xs := segment50_0) (ys := primes50_1) (by decide) (by decide)
    segment50_0_eq primes50_1_eq

private def lengths50 : List ℕ := [1, 2, 2, 3, 1, 5, 1, 1, 1, 1, 10, 3, 2, 2, 4, 1, 1, 2, 1, 1, 3, 3, 2, 2, 2, 1, 3, 3, 2, 1, 2, 1, 1, 2, 3, 2, 1, 2, 9, 2, 4, 3, 6, 8, 1, 1, 3, 1, 3, 2, 2, 3, 2, 2, 2, 4, 4, 3, 7, 1, 3, 2, 1, 3, 7, 1, 1, 2, 1, 1, 2, 4, 4, 1, 4, 3, 1, 1, 1, 2, 3, 3, 2, 4, 2, 2, 1, 1, 2, 1, 3, 2, 5, 4, 1, 2, 3, 3, 2, 2]

theorem clusterBlock50 :
    VerifiedClusterBlock ⟨4800, 135367, some 135353⟩ ⟨4900, 138179, some 138163⟩ := by
  refine ⟨primes50_0, lengths50, primes50_0_eq, ?_, by decide +kernel⟩
  exact (encodedLengths_eq 4800 100 (by decide) (by decide +kernel)).trans (by decide +kernel)

private def segment51_0 : List ℕ := [138179, 138181, 138191, 138197, 138209, 138239, 138241, 138247, 138251, 138283, 138289, 138311, 138319, 138323, 138337, 138349, 138371, 138373]

private theorem segment51_0_eq : primesIn 138179 138379 = segment51_0 := by decide +kernel

private def segment51_1 : List ℕ := [138389, 138401, 138403, 138407, 138427, 138433, 138449, 138451, 138461, 138469, 138493, 138497, 138511, 138517, 138547, 138559, 138563, 138569, 138571, 138577]

private theorem segment51_1_eq : primesIn 138379 138579 = segment51_1 := by decide +kernel

private def segment51_2 : List ℕ := [138581, 138587, 138599, 138617, 138629, 138637, 138641, 138647, 138661, 138679, 138683, 138727, 138731, 138739, 138763]

private theorem segment51_2_eq : primesIn 138579 138779 = segment51_2 := by decide +kernel

private def segment51_3 : List ℕ := [138793, 138797, 138799, 138821, 138829, 138841, 138863, 138869, 138883, 138889, 138893, 138899, 138917, 138923, 138937, 138959, 138967, 138977]

private theorem segment51_3_eq : primesIn 138779 138979 = segment51_3 := by decide +kernel

private def segment51_4 : List ℕ := [139021, 139033, 139067, 139079, 139091, 139109, 139121, 139123, 139133, 139169, 139177]

private theorem segment51_4_eq : primesIn 138979 139179 = segment51_4 := by decide +kernel

private def segment51_5 : List ℕ := [139187, 139199, 139201, 139241, 139267, 139273, 139291, 139297, 139301, 139303, 139309, 139313, 139333, 139339, 139343, 139361, 139367, 139369]

private theorem segment51_5_eq : primesIn 139179 139379 = segment51_5 := by decide +kernel

private def segment51_6 : List ℕ := [139387, 139393, 139397, 139409, 139423, 139429, 139439, 139457, 139459, 139483, 139487, 139493, 139501, 139511, 139537, 139547, 139571]

private theorem segment51_6_eq : primesIn 139379 139579 = segment51_6 := by decide +kernel

private def segment51_7 : List ℕ := [139589, 139591, 139597, 139609, 139619, 139627, 139661, 139663, 139681, 139697, 139703, 139709, 139721, 139729, 139739, 139747, 139753, 139759]

private theorem segment51_7_eq : primesIn 139579 139779 = segment51_7 := by decide +kernel

private def segment51_8 : List ℕ := [139787, 139801, 139813, 139831, 139837, 139861, 139871, 139883, 139891, 139901, 139907, 139921, 139939, 139943, 139967, 139969]

private theorem segment51_8_eq : primesIn 139779 139979 = segment51_8 := by decide +kernel

private def segment51_9 : List ℕ := [139981, 139987, 139991, 139999, 140009, 140053, 140057, 140069, 140071, 140111, 140123, 140143, 140159, 140167, 140171, 140177]

private theorem segment51_9_eq : primesIn 139979 140179 = segment51_9 := by decide +kernel

private def segment51_10 : List ℕ := [140191, 140197, 140207, 140221, 140227, 140237, 140249, 140263, 140269, 140281, 140297, 140317, 140321, 140333, 140339, 140351, 140363]

private theorem segment51_10_eq : primesIn 140179 140379 = segment51_10 := by decide +kernel

private def segment51_11 : List ℕ := [140381, 140401, 140407, 140411, 140417, 140419, 140423, 140443, 140449, 140453, 140473, 140477, 140521, 140527, 140533, 140549, 140551, 140557]

private theorem segment51_11_eq : primesIn 140379 140579 = segment51_11 := by decide +kernel

private def segment51_12 : List ℕ := [140587, 140593, 140603, 140611, 140617, 140627, 140629, 140639, 140659, 140663, 140677, 140681, 140683, 140689, 140717, 140729, 140731, 140741, 140759, 140761, 140773]

private theorem segment51_12_eq : primesIn 140579 140779 = segment51_12 := by decide +kernel

private def segment51_13 : List ℕ := [140779, 140797, 140813, 140827, 140831, 140837, 140839]

private theorem segment51_13_eq : primesIn 140779 140863 = segment51_13 := by decide +kernel

private def primes51_13 : List ℕ := segment51_13

private theorem primes51_13_eq : primesIn 140779 140863 = primes51_13 :=
  segment51_13_eq

private def primes51_12 : List ℕ := segment51_12 ++ primes51_13

private theorem primes51_12_eq : primesIn 140579 140863 = primes51_12 := by
  unfold primes51_12
  exact primesIn_join_checked (a := 140579) (b := 140779) (c := 140863)
    (xs := segment51_12) (ys := primes51_13) (by decide) (by decide)
    segment51_12_eq primes51_13_eq

private def primes51_11 : List ℕ := segment51_11 ++ primes51_12

private theorem primes51_11_eq : primesIn 140379 140863 = primes51_11 := by
  unfold primes51_11
  exact primesIn_join_checked (a := 140379) (b := 140579) (c := 140863)
    (xs := segment51_11) (ys := primes51_12) (by decide) (by decide)
    segment51_11_eq primes51_12_eq

private def primes51_10 : List ℕ := segment51_10 ++ primes51_11

private theorem primes51_10_eq : primesIn 140179 140863 = primes51_10 := by
  unfold primes51_10
  exact primesIn_join_checked (a := 140179) (b := 140379) (c := 140863)
    (xs := segment51_10) (ys := primes51_11) (by decide) (by decide)
    segment51_10_eq primes51_11_eq

private def primes51_9 : List ℕ := segment51_9 ++ primes51_10

private theorem primes51_9_eq : primesIn 139979 140863 = primes51_9 := by
  unfold primes51_9
  exact primesIn_join_checked (a := 139979) (b := 140179) (c := 140863)
    (xs := segment51_9) (ys := primes51_10) (by decide) (by decide)
    segment51_9_eq primes51_10_eq

private def primes51_8 : List ℕ := segment51_8 ++ primes51_9

private theorem primes51_8_eq : primesIn 139779 140863 = primes51_8 := by
  unfold primes51_8
  exact primesIn_join_checked (a := 139779) (b := 139979) (c := 140863)
    (xs := segment51_8) (ys := primes51_9) (by decide) (by decide)
    segment51_8_eq primes51_9_eq

private def primes51_7 : List ℕ := segment51_7 ++ primes51_8

private theorem primes51_7_eq : primesIn 139579 140863 = primes51_7 := by
  unfold primes51_7
  exact primesIn_join_checked (a := 139579) (b := 139779) (c := 140863)
    (xs := segment51_7) (ys := primes51_8) (by decide) (by decide)
    segment51_7_eq primes51_8_eq

private def primes51_6 : List ℕ := segment51_6 ++ primes51_7

private theorem primes51_6_eq : primesIn 139379 140863 = primes51_6 := by
  unfold primes51_6
  exact primesIn_join_checked (a := 139379) (b := 139579) (c := 140863)
    (xs := segment51_6) (ys := primes51_7) (by decide) (by decide)
    segment51_6_eq primes51_7_eq

private def primes51_5 : List ℕ := segment51_5 ++ primes51_6

private theorem primes51_5_eq : primesIn 139179 140863 = primes51_5 := by
  unfold primes51_5
  exact primesIn_join_checked (a := 139179) (b := 139379) (c := 140863)
    (xs := segment51_5) (ys := primes51_6) (by decide) (by decide)
    segment51_5_eq primes51_6_eq

private def primes51_4 : List ℕ := segment51_4 ++ primes51_5

private theorem primes51_4_eq : primesIn 138979 140863 = primes51_4 := by
  unfold primes51_4
  exact primesIn_join_checked (a := 138979) (b := 139179) (c := 140863)
    (xs := segment51_4) (ys := primes51_5) (by decide) (by decide)
    segment51_4_eq primes51_5_eq

private def primes51_3 : List ℕ := segment51_3 ++ primes51_4

private theorem primes51_3_eq : primesIn 138779 140863 = primes51_3 := by
  unfold primes51_3
  exact primesIn_join_checked (a := 138779) (b := 138979) (c := 140863)
    (xs := segment51_3) (ys := primes51_4) (by decide) (by decide)
    segment51_3_eq primes51_4_eq

private def primes51_2 : List ℕ := segment51_2 ++ primes51_3

private theorem primes51_2_eq : primesIn 138579 140863 = primes51_2 := by
  unfold primes51_2
  exact primesIn_join_checked (a := 138579) (b := 138779) (c := 140863)
    (xs := segment51_2) (ys := primes51_3) (by decide) (by decide)
    segment51_2_eq primes51_3_eq

private def primes51_1 : List ℕ := segment51_1 ++ primes51_2

private theorem primes51_1_eq : primesIn 138379 140863 = primes51_1 := by
  unfold primes51_1
  exact primesIn_join_checked (a := 138379) (b := 138579) (c := 140863)
    (xs := segment51_1) (ys := primes51_2) (by decide) (by decide)
    segment51_1_eq primes51_2_eq

private def primes51_0 : List ℕ := segment51_0 ++ primes51_1

private theorem primes51_0_eq : primesIn 138179 140863 = primes51_0 := by
  unfold primes51_0
  exact primesIn_join_checked (a := 138179) (b := 138379) (c := 140863)
    (xs := segment51_0) (ys := primes51_1) (by decide) (by decide)
    segment51_0_eq primes51_1_eq

private def lengths51 : List ℕ := [4, 1, 4, 2, 3, 1, 1, 2, 1, 3, 2, 4, 2, 2, 1, 7, 1, 1, 4, 1, 2, 3, 1, 3, 2, 1, 2, 4, 2, 1, 3, 1, 1, 1, 1, 1, 1, 3, 3, 2, 1, 2, 6, 3, 3, 3, 1, 3, 2, 5, 2, 1, 3, 3, 2, 1, 3, 6, 1, 1, 1, 2, 2, 4, 1, 2, 2, 5, 2, 2, 1, 1, 1, 4, 3, 3, 1, 2, 1, 1, 2, 2, 1, 1, 1, 6, 3, 2, 3, 3, 8, 2, 4, 1, 3, 2, 2, 1, 1, 4]

theorem clusterBlock51 :
    VerifiedClusterBlock ⟨4900, 138179, some 138163⟩ ⟨5000, 140863, some 140839⟩ := by
  refine ⟨primes51_0, lengths51, primes51_0_eq, ?_, by decide +kernel⟩
  exact (encodedLengths_eq 4900 100 (by decide) (by decide +kernel)).trans (by decide +kernel)

private def segment52_0 : List ℕ := [140863, 140867, 140869, 140891, 140893, 140897, 140909, 140929, 140939, 140977, 140983, 140989, 141023, 141041, 141061]

private theorem segment52_0_eq : primesIn 140863 141063 = segment52_0 := by decide +kernel

private def segment52_1 : List ℕ := [141067, 141073, 141079, 141101, 141107, 141121, 141131, 141157, 141161, 141179, 141181, 141199, 141209, 141221, 141223, 141233, 141241, 141257]

private theorem segment52_1_eq : primesIn 141063 141263 = segment52_1 := by decide +kernel

private def segment52_2 : List ℕ := [141263, 141269, 141277, 141283, 141301, 141307, 141311, 141319, 141353, 141359, 141371, 141397, 141403, 141413, 141439, 141443, 141461]

private theorem segment52_2_eq : primesIn 141263 141463 = segment52_2 := by decide +kernel

private def segment52_3 : List ℕ := [141481, 141497, 141499, 141509, 141511, 141529, 141539, 141551, 141587, 141601, 141613, 141619, 141623, 141629, 141637, 141649, 141653]

private theorem segment52_3_eq : primesIn 141463 141663 = segment52_3 := by decide +kernel

private def segment52_4 : List ℕ := [141667, 141671, 141677, 141679, 141689, 141697, 141707, 141709, 141719, 141731, 141761, 141767, 141769, 141773, 141793, 141803, 141811, 141829, 141833, 141851, 141853]

private theorem segment52_4_eq : primesIn 141663 141863 = segment52_4 := by decide +kernel

private def segment52_5 : List ℕ := [141863, 141871, 141907, 141917, 141931, 141937, 141941, 141959, 141961, 141971, 141991, 142007, 142019, 142031, 142039, 142049, 142057, 142061]

private theorem segment52_5_eq : primesIn 141863 142063 = segment52_5 := by decide +kernel

private def segment52_6 : List ℕ := [142067, 142097, 142099, 142111, 142123, 142151, 142157, 142159, 142169, 142183, 142189, 142193, 142211, 142217, 142223, 142231, 142237]

private theorem segment52_6_eq : primesIn 142063 142263 = segment52_6 := by decide +kernel

private def segment52_7 : List ℕ := [142271, 142297, 142319, 142327, 142357, 142369, 142381, 142391, 142403, 142421, 142427, 142433, 142453]

private theorem segment52_7_eq : primesIn 142263 142463 = segment52_7 := by decide +kernel

private def segment52_8 : List ℕ := [142469, 142501, 142529, 142537, 142543, 142547, 142553, 142559, 142567, 142573, 142589, 142591, 142601, 142607, 142609, 142619, 142657]

private theorem segment52_8_eq : primesIn 142463 142663 = segment52_8 := by decide +kernel

private def segment52_9 : List ℕ := [142673, 142697, 142699, 142711, 142733, 142757, 142759, 142771, 142787, 142789, 142799, 142811, 142837, 142841]

private theorem segment52_9_eq : primesIn 142663 142863 = segment52_9 := by decide +kernel

private def segment52_10 : List ℕ := [142867, 142871, 142873, 142897, 142903, 142907, 142939, 142949, 142963, 142969, 142973, 142979, 142981, 142993, 143053]

private theorem segment52_10_eq : primesIn 142863 143063 = segment52_10 := by decide +kernel

private def segment52_11 : List ℕ := [143063, 143093, 143107, 143111, 143113, 143137, 143141, 143159, 143177, 143197, 143239, 143243, 143249, 143257, 143261]

private theorem segment52_11_eq : primesIn 143063 143263 = segment52_11 := by decide +kernel

private def segment52_12 : List ℕ := [143263, 143281, 143287, 143291, 143329, 143333, 143357, 143387, 143401, 143413, 143419, 143443, 143461]

private theorem segment52_12_eq : primesIn 143263 143463 = segment52_12 := by decide +kernel

private def segment52_13 : List ℕ := [143467, 143477, 143483, 143489, 143501, 143503, 143509, 143513, 143519, 143527, 143537, 143551, 143567, 143569, 143573, 143593, 143609, 143617, 143629, 143651, 143653]

private theorem segment52_13_eq : primesIn 143463 143663 = segment52_13 := by decide +kernel

private def segment52_14 : List ℕ := [143669, 143677, 143687]

private theorem segment52_14_eq : primesIn 143663 143699 = segment52_14 := by decide +kernel

private def primes52_14 : List ℕ := segment52_14

private theorem primes52_14_eq : primesIn 143663 143699 = primes52_14 :=
  segment52_14_eq

private def primes52_13 : List ℕ := segment52_13 ++ primes52_14

private theorem primes52_13_eq : primesIn 143463 143699 = primes52_13 := by
  unfold primes52_13
  exact primesIn_join_checked (a := 143463) (b := 143663) (c := 143699)
    (xs := segment52_13) (ys := primes52_14) (by decide) (by decide)
    segment52_13_eq primes52_14_eq

private def primes52_12 : List ℕ := segment52_12 ++ primes52_13

private theorem primes52_12_eq : primesIn 143263 143699 = primes52_12 := by
  unfold primes52_12
  exact primesIn_join_checked (a := 143263) (b := 143463) (c := 143699)
    (xs := segment52_12) (ys := primes52_13) (by decide) (by decide)
    segment52_12_eq primes52_13_eq

private def primes52_11 : List ℕ := segment52_11 ++ primes52_12

private theorem primes52_11_eq : primesIn 143063 143699 = primes52_11 := by
  unfold primes52_11
  exact primesIn_join_checked (a := 143063) (b := 143263) (c := 143699)
    (xs := segment52_11) (ys := primes52_12) (by decide) (by decide)
    segment52_11_eq primes52_12_eq

private def primes52_10 : List ℕ := segment52_10 ++ primes52_11

private theorem primes52_10_eq : primesIn 142863 143699 = primes52_10 := by
  unfold primes52_10
  exact primesIn_join_checked (a := 142863) (b := 143063) (c := 143699)
    (xs := segment52_10) (ys := primes52_11) (by decide) (by decide)
    segment52_10_eq primes52_11_eq

private def primes52_9 : List ℕ := segment52_9 ++ primes52_10

private theorem primes52_9_eq : primesIn 142663 143699 = primes52_9 := by
  unfold primes52_9
  exact primesIn_join_checked (a := 142663) (b := 142863) (c := 143699)
    (xs := segment52_9) (ys := primes52_10) (by decide) (by decide)
    segment52_9_eq primes52_10_eq

private def primes52_8 : List ℕ := segment52_8 ++ primes52_9

private theorem primes52_8_eq : primesIn 142463 143699 = primes52_8 := by
  unfold primes52_8
  exact primesIn_join_checked (a := 142463) (b := 142663) (c := 143699)
    (xs := segment52_8) (ys := primes52_9) (by decide) (by decide)
    segment52_8_eq primes52_9_eq

private def primes52_7 : List ℕ := segment52_7 ++ primes52_8

private theorem primes52_7_eq : primesIn 142263 143699 = primes52_7 := by
  unfold primes52_7
  exact primesIn_join_checked (a := 142263) (b := 142463) (c := 143699)
    (xs := segment52_7) (ys := primes52_8) (by decide) (by decide)
    segment52_7_eq primes52_8_eq

private def primes52_6 : List ℕ := segment52_6 ++ primes52_7

private theorem primes52_6_eq : primesIn 142063 143699 = primes52_6 := by
  unfold primes52_6
  exact primesIn_join_checked (a := 142063) (b := 142263) (c := 143699)
    (xs := segment52_6) (ys := primes52_7) (by decide) (by decide)
    segment52_6_eq primes52_7_eq

private def primes52_5 : List ℕ := segment52_5 ++ primes52_6

private theorem primes52_5_eq : primesIn 141863 143699 = primes52_5 := by
  unfold primes52_5
  exact primesIn_join_checked (a := 141863) (b := 142063) (c := 143699)
    (xs := segment52_5) (ys := primes52_6) (by decide) (by decide)
    segment52_5_eq primes52_6_eq

private def primes52_4 : List ℕ := segment52_4 ++ primes52_5

private theorem primes52_4_eq : primesIn 141663 143699 = primes52_4 := by
  unfold primes52_4
  exact primesIn_join_checked (a := 141663) (b := 141863) (c := 143699)
    (xs := segment52_4) (ys := primes52_5) (by decide) (by decide)
    segment52_4_eq primes52_5_eq

private def primes52_3 : List ℕ := segment52_3 ++ primes52_4

private theorem primes52_3_eq : primesIn 141463 143699 = primes52_3 := by
  unfold primes52_3
  exact primesIn_join_checked (a := 141463) (b := 141663) (c := 143699)
    (xs := segment52_3) (ys := primes52_4) (by decide) (by decide)
    segment52_3_eq primes52_4_eq

private def primes52_2 : List ℕ := segment52_2 ++ primes52_3

private theorem primes52_2_eq : primesIn 141263 143699 = primes52_2 := by
  unfold primes52_2
  exact primesIn_join_checked (a := 141263) (b := 141463) (c := 143699)
    (xs := segment52_2) (ys := primes52_3) (by decide) (by decide)
    segment52_2_eq primes52_3_eq

private def primes52_1 : List ℕ := segment52_1 ++ primes52_2

private theorem primes52_1_eq : primesIn 141063 143699 = primes52_1 := by
  unfold primes52_1
  exact primesIn_join_checked (a := 141063) (b := 141263) (c := 143699)
    (xs := segment52_1) (ys := primes52_2) (by decide) (by decide)
    segment52_1_eq primes52_2_eq

private def primes52_0 : List ℕ := segment52_0 ++ primes52_1

private theorem primes52_0_eq : primesIn 140863 143699 = primes52_0 := by
  unfold primes52_0
  exact primesIn_join_checked (a := 140863) (b := 141063) (c := 143699)
    (xs := segment52_0) (ys := primes52_1) (by decide) (by decide)
    segment52_0_eq primes52_1_eq

private def lengths52 : List ℕ := [3, 3, 1, 2, 3, 1, 1, 4, 2, 2, 2, 2, 2, 4, 5, 4, 2, 1, 3, 2, 1, 1, 4, 2, 1, 1, 1, 5, 2, 9, 1, 4, 3, 2, 4, 2, 3, 3, 1, 1, 1, 6, 2, 1, 1, 4, 3, 5, 1, 1, 2, 1, 1, 2, 1, 3, 1, 1, 1, 8, 6, 1, 1, 2, 1, 1, 2, 1, 3, 1, 2, 3, 3, 2, 5, 1, 2, 1, 3, 2, 1, 1, 1, 6, 3, 2, 1, 1, 1, 2, 1, 5, 7, 1, 3, 1, 2, 1, 2, 3]

theorem clusterBlock52 :
    VerifiedClusterBlock ⟨5000, 140863, some 140839⟩ ⟨5100, 143699, some 143687⟩ := by
  refine ⟨primes52_0, lengths52, primes52_0_eq, ?_, by decide +kernel⟩
  exact (encodedLengths_eq 5000 100 (by decide) (by decide +kernel)).trans (by decide +kernel)

private def segment53_0 : List ℕ := [143699, 143711, 143719, 143729, 143743, 143779, 143791, 143797, 143807, 143813, 143821, 143827, 143831, 143833, 143873, 143879, 143881]

private theorem segment53_0_eq : primesIn 143699 143899 = segment53_0 := by decide +kernel

private def segment53_1 : List ℕ := [143909, 143947, 143953, 143971, 143977, 143981, 143999, 144013, 144031, 144037, 144061, 144071, 144073]

private theorem segment53_1_eq : primesIn 143899 144099 = segment53_1 := by decide +kernel

private def segment53_2 : List ℕ := [144103, 144139, 144161, 144163, 144167, 144169, 144173, 144203, 144223, 144241, 144247, 144253, 144259, 144271, 144289]

private theorem segment53_2_eq : primesIn 144099 144299 = segment53_2 := by decide +kernel

private def segment53_3 : List ℕ := [144299, 144307, 144311, 144323, 144341, 144349, 144379, 144383, 144407, 144409, 144413, 144427, 144439, 144451, 144461, 144479, 144481, 144497]

private theorem segment53_3_eq : primesIn 144299 144499 = segment53_3 := by decide +kernel

private def segment53_4 : List ℕ := [144511, 144539, 144541, 144563, 144569, 144577, 144583, 144589, 144593, 144611, 144629, 144659, 144667, 144671]

private theorem segment53_4_eq : primesIn 144499 144699 = segment53_4 := by decide +kernel

private def segment53_5 : List ℕ := [144701, 144709, 144719, 144731, 144737, 144751, 144757, 144763, 144773, 144779, 144791, 144817, 144829, 144839, 144847, 144883, 144887, 144889]

private theorem segment53_5_eq : primesIn 144699 144899 = segment53_5 := by decide +kernel

private def segment53_6 : List ℕ := [144899, 144917, 144931, 144941, 144961, 144967, 144973, 144983, 145007, 145009, 145021, 145031, 145037, 145043, 145063, 145069, 145091]

private theorem segment53_6_eq : primesIn 144899 145099 = segment53_6 := by decide +kernel

private def segment53_7 : List ℕ := [145109, 145121, 145133, 145139, 145177, 145193, 145207, 145213, 145219, 145253, 145259, 145267, 145283, 145289]

private theorem segment53_7_eq : primesIn 145099 145299 = segment53_7 := by decide +kernel

private def segment53_8 : List ℕ := [145303, 145307, 145349, 145361, 145381, 145391, 145399, 145417, 145423, 145433, 145441, 145451, 145459, 145463, 145471, 145477, 145487]

private theorem segment53_8_eq : primesIn 145299 145499 = segment53_8 := by decide +kernel

private def segment53_9 : List ℕ := [145501, 145511, 145513, 145517, 145531, 145543, 145547, 145549, 145577, 145589, 145601, 145603, 145633, 145637, 145643, 145661, 145679, 145681, 145687]

private theorem segment53_9_eq : primesIn 145499 145699 = segment53_9 := by decide +kernel

private def segment53_10 : List ℕ := [145703, 145709, 145721, 145723, 145753, 145757, 145759, 145771, 145777, 145799, 145807, 145819, 145823, 145829, 145861, 145879, 145897]

private theorem segment53_10_eq : primesIn 145699 145899 = segment53_10 := by decide +kernel

private def segment53_11 : List ℕ := [145903, 145931, 145933, 145949, 145963, 145967, 145969, 145987, 145991, 146009, 146011, 146021, 146023, 146033, 146051, 146057, 146059, 146063, 146077, 146093]

private theorem segment53_11_eq : primesIn 145899 146099 = segment53_11 := by decide +kernel

private def segment53_12 : List ℕ := [146099, 146117, 146141, 146161, 146173, 146191, 146197, 146203, 146213, 146221, 146239, 146249, 146273, 146291, 146297]

private theorem segment53_12_eq : primesIn 146099 146299 = segment53_12 := by decide +kernel

private def segment53_13 : List ℕ := [146299, 146309, 146317, 146323, 146347, 146359, 146369, 146381, 146383, 146389]

private theorem segment53_13_eq : primesIn 146299 146407 = segment53_13 := by decide +kernel

private def primes53_13 : List ℕ := segment53_13

private theorem primes53_13_eq : primesIn 146299 146407 = primes53_13 :=
  segment53_13_eq

private def primes53_12 : List ℕ := segment53_12 ++ primes53_13

private theorem primes53_12_eq : primesIn 146099 146407 = primes53_12 := by
  unfold primes53_12
  exact primesIn_join_checked (a := 146099) (b := 146299) (c := 146407)
    (xs := segment53_12) (ys := primes53_13) (by decide) (by decide)
    segment53_12_eq primes53_13_eq

private def primes53_11 : List ℕ := segment53_11 ++ primes53_12

private theorem primes53_11_eq : primesIn 145899 146407 = primes53_11 := by
  unfold primes53_11
  exact primesIn_join_checked (a := 145899) (b := 146099) (c := 146407)
    (xs := segment53_11) (ys := primes53_12) (by decide) (by decide)
    segment53_11_eq primes53_12_eq

private def primes53_10 : List ℕ := segment53_10 ++ primes53_11

private theorem primes53_10_eq : primesIn 145699 146407 = primes53_10 := by
  unfold primes53_10
  exact primesIn_join_checked (a := 145699) (b := 145899) (c := 146407)
    (xs := segment53_10) (ys := primes53_11) (by decide) (by decide)
    segment53_10_eq primes53_11_eq

private def primes53_9 : List ℕ := segment53_9 ++ primes53_10

private theorem primes53_9_eq : primesIn 145499 146407 = primes53_9 := by
  unfold primes53_9
  exact primesIn_join_checked (a := 145499) (b := 145699) (c := 146407)
    (xs := segment53_9) (ys := primes53_10) (by decide) (by decide)
    segment53_9_eq primes53_10_eq

private def primes53_8 : List ℕ := segment53_8 ++ primes53_9

private theorem primes53_8_eq : primesIn 145299 146407 = primes53_8 := by
  unfold primes53_8
  exact primesIn_join_checked (a := 145299) (b := 145499) (c := 146407)
    (xs := segment53_8) (ys := primes53_9) (by decide) (by decide)
    segment53_8_eq primes53_9_eq

private def primes53_7 : List ℕ := segment53_7 ++ primes53_8

private theorem primes53_7_eq : primesIn 145099 146407 = primes53_7 := by
  unfold primes53_7
  exact primesIn_join_checked (a := 145099) (b := 145299) (c := 146407)
    (xs := segment53_7) (ys := primes53_8) (by decide) (by decide)
    segment53_7_eq primes53_8_eq

private def primes53_6 : List ℕ := segment53_6 ++ primes53_7

private theorem primes53_6_eq : primesIn 144899 146407 = primes53_6 := by
  unfold primes53_6
  exact primesIn_join_checked (a := 144899) (b := 145099) (c := 146407)
    (xs := segment53_6) (ys := primes53_7) (by decide) (by decide)
    segment53_6_eq primes53_7_eq

private def primes53_5 : List ℕ := segment53_5 ++ primes53_6

private theorem primes53_5_eq : primesIn 144699 146407 = primes53_5 := by
  unfold primes53_5
  exact primesIn_join_checked (a := 144699) (b := 144899) (c := 146407)
    (xs := segment53_5) (ys := primes53_6) (by decide) (by decide)
    segment53_5_eq primes53_6_eq

private def primes53_4 : List ℕ := segment53_4 ++ primes53_5

private theorem primes53_4_eq : primesIn 144499 146407 = primes53_4 := by
  unfold primes53_4
  exact primesIn_join_checked (a := 144499) (b := 144699) (c := 146407)
    (xs := segment53_4) (ys := primes53_5) (by decide) (by decide)
    segment53_4_eq primes53_5_eq

private def primes53_3 : List ℕ := segment53_3 ++ primes53_4

private theorem primes53_3_eq : primesIn 144299 146407 = primes53_3 := by
  unfold primes53_3
  exact primesIn_join_checked (a := 144299) (b := 144499) (c := 146407)
    (xs := segment53_3) (ys := primes53_4) (by decide) (by decide)
    segment53_3_eq primes53_4_eq

private def primes53_2 : List ℕ := segment53_2 ++ primes53_3

private theorem primes53_2_eq : primesIn 144099 146407 = primes53_2 := by
  unfold primes53_2
  exact primesIn_join_checked (a := 144099) (b := 144299) (c := 146407)
    (xs := segment53_2) (ys := primes53_3) (by decide) (by decide)
    segment53_2_eq primes53_3_eq

private def primes53_1 : List ℕ := segment53_1 ++ primes53_2

private theorem primes53_1_eq : primesIn 143899 146407 = primes53_1 := by
  unfold primes53_1
  exact primesIn_join_checked (a := 143899) (b := 144099) (c := 146407)
    (xs := segment53_1) (ys := primes53_2) (by decide) (by decide)
    segment53_1_eq primes53_2_eq

private def primes53_0 : List ℕ := segment53_0 ++ primes53_1

private theorem primes53_0_eq : primesIn 143699 146407 = primes53_0 := by
  unfold primes53_0
  exact primesIn_join_checked (a := 143699) (b := 143899) (c := 146407)
    (xs := segment53_0) (ys := primes53_1) (by decide) (by decide)
    segment53_0_eq primes53_1_eq

private def lengths53 : List ℕ := [1, 3, 1, 1, 8, 3, 1, 2, 3, 1, 1, 2, 3, 1, 1, 5, 1, 1, 4, 1, 4, 1, 2, 2, 3, 1, 1, 2, 2, 1, 1, 2, 6, 1, 1, 3, 3, 2, 5, 1, 1, 3, 4, 1, 2, 4, 2, 4, 2, 1, 1, 1, 2, 1, 1, 3, 3, 2, 2, 1, 1, 3, 10, 4, 1, 3, 1, 1, 2, 3, 1, 3, 2, 2, 3, 2, 2, 3, 1, 1, 2, 2, 1, 3, 2, 5, 4, 1, 2, 1, 1, 1, 1, 5, 2, 1, 6, 1, 2, 3]

theorem clusterBlock53 :
    VerifiedClusterBlock ⟨5100, 143699, some 143687⟩ ⟨5200, 146407, some 146389⟩ := by
  refine ⟨primes53_0, lengths53, primes53_0_eq, ?_, by decide +kernel⟩
  exact (encodedLengths_eq 5100 100 (by decide) (by decide +kernel)).trans (by decide +kernel)

private def segment54_0 : List ℕ := [146407, 146417, 146423, 146437, 146449, 146477, 146513, 146519, 146521, 146527, 146539, 146543, 146563, 146581, 146603]

private theorem segment54_0_eq : primesIn 146407 146607 = segment54_0 := by decide +kernel

private def segment54_1 : List ℕ := [146609, 146617, 146639, 146647, 146669, 146677, 146681, 146683, 146701, 146719, 146743, 146749, 146767, 146777, 146801]

private theorem segment54_1_eq : primesIn 146607 146807 = segment54_1 := by decide +kernel

private def segment54_2 : List ℕ := [146807, 146819, 146833, 146837, 146843, 146849, 146857, 146891, 146893, 146917, 146921, 146933, 146941, 146953, 146977, 146983, 146987, 146989]

private theorem segment54_2_eq : primesIn 146807 147007 = segment54_2 := by decide +kernel

private def segment54_3 : List ℕ := [147011, 147029, 147031, 147047, 147073, 147083, 147089, 147097, 147107, 147137, 147139, 147151, 147163, 147179, 147197]

private theorem segment54_3_eq : primesIn 147007 147207 = segment54_3 := by decide +kernel

private def segment54_4 : List ℕ := [147209, 147211, 147221, 147227, 147229, 147253, 147263, 147283, 147289, 147293, 147299, 147311, 147319, 147331, 147341, 147347, 147353, 147377, 147391, 147397, 147401]

private theorem segment54_4_eq : primesIn 147207 147407 = segment54_4 := by decide +kernel

private def segment54_5 : List ℕ := [147409, 147419, 147449, 147451, 147457, 147481, 147487, 147503, 147517, 147541, 147547, 147551, 147557, 147571, 147583]

private theorem segment54_5_eq : primesIn 147407 147607 = segment54_5 := by decide +kernel

private def segment54_6 : List ℕ := [147607, 147613, 147617, 147629, 147647, 147661, 147671, 147673, 147689, 147703, 147709, 147727, 147739, 147743, 147761, 147769, 147773, 147779, 147787, 147793, 147799]

private theorem segment54_6_eq : primesIn 147607 147807 = segment54_6 := by decide +kernel

private def segment54_7 : List ℕ := [147811, 147827, 147853, 147859, 147863, 147881, 147919, 147937, 147949, 147977, 147997]

private theorem segment54_7_eq : primesIn 147807 148007 = segment54_7 := by decide +kernel

private def segment54_8 : List ℕ := [148013, 148021, 148061, 148063, 148073, 148079, 148091, 148123, 148139, 148147, 148151, 148153, 148157, 148171, 148193, 148199, 148201]

private theorem segment54_8_eq : primesIn 148007 148207 = segment54_8 := by decide +kernel

private def segment54_9 : List ℕ := [148207, 148229, 148243, 148249, 148279, 148301, 148303, 148331, 148339, 148361, 148367, 148381, 148387, 148399, 148403]

private theorem segment54_9_eq : primesIn 148207 148407 = segment54_9 := by decide +kernel

private def segment54_10 : List ℕ := [148411, 148429, 148439, 148457, 148469, 148471, 148483, 148501, 148513, 148517, 148531, 148537, 148549, 148573, 148579]

private theorem segment54_10_eq : primesIn 148407 148607 = segment54_10 := by decide +kernel

private def segment54_11 : List ℕ := [148609, 148627, 148633, 148639, 148663, 148667, 148669, 148691, 148693, 148711, 148721, 148723, 148727, 148747, 148763, 148781, 148783, 148793]

private theorem segment54_11_eq : primesIn 148607 148807 = segment54_11 := by decide +kernel

private def segment54_12 : List ℕ := [148817, 148829, 148853, 148859, 148861, 148867, 148873, 148891]

private theorem segment54_12_eq : primesIn 148807 148913 = segment54_12 := by decide +kernel

private def primes54_12 : List ℕ := segment54_12

private theorem primes54_12_eq : primesIn 148807 148913 = primes54_12 :=
  segment54_12_eq

private def primes54_11 : List ℕ := segment54_11 ++ primes54_12

private theorem primes54_11_eq : primesIn 148607 148913 = primes54_11 := by
  unfold primes54_11
  exact primesIn_join_checked (a := 148607) (b := 148807) (c := 148913)
    (xs := segment54_11) (ys := primes54_12) (by decide) (by decide)
    segment54_11_eq primes54_12_eq

private def primes54_10 : List ℕ := segment54_10 ++ primes54_11

private theorem primes54_10_eq : primesIn 148407 148913 = primes54_10 := by
  unfold primes54_10
  exact primesIn_join_checked (a := 148407) (b := 148607) (c := 148913)
    (xs := segment54_10) (ys := primes54_11) (by decide) (by decide)
    segment54_10_eq primes54_11_eq

private def primes54_9 : List ℕ := segment54_9 ++ primes54_10

private theorem primes54_9_eq : primesIn 148207 148913 = primes54_9 := by
  unfold primes54_9
  exact primesIn_join_checked (a := 148207) (b := 148407) (c := 148913)
    (xs := segment54_9) (ys := primes54_10) (by decide) (by decide)
    segment54_9_eq primes54_10_eq

private def primes54_8 : List ℕ := segment54_8 ++ primes54_9

private theorem primes54_8_eq : primesIn 148007 148913 = primes54_8 := by
  unfold primes54_8
  exact primesIn_join_checked (a := 148007) (b := 148207) (c := 148913)
    (xs := segment54_8) (ys := primes54_9) (by decide) (by decide)
    segment54_8_eq primes54_9_eq

private def primes54_7 : List ℕ := segment54_7 ++ primes54_8

private theorem primes54_7_eq : primesIn 147807 148913 = primes54_7 := by
  unfold primes54_7
  exact primesIn_join_checked (a := 147807) (b := 148007) (c := 148913)
    (xs := segment54_7) (ys := primes54_8) (by decide) (by decide)
    segment54_7_eq primes54_8_eq

private def primes54_6 : List ℕ := segment54_6 ++ primes54_7

private theorem primes54_6_eq : primesIn 147607 148913 = primes54_6 := by
  unfold primes54_6
  exact primesIn_join_checked (a := 147607) (b := 147807) (c := 148913)
    (xs := segment54_6) (ys := primes54_7) (by decide) (by decide)
    segment54_6_eq primes54_7_eq

private def primes54_5 : List ℕ := segment54_5 ++ primes54_6

private theorem primes54_5_eq : primesIn 147407 148913 = primes54_5 := by
  unfold primes54_5
  exact primesIn_join_checked (a := 147407) (b := 147607) (c := 148913)
    (xs := segment54_5) (ys := primes54_6) (by decide) (by decide)
    segment54_5_eq primes54_6_eq

private def primes54_4 : List ℕ := segment54_4 ++ primes54_5

private theorem primes54_4_eq : primesIn 147207 148913 = primes54_4 := by
  unfold primes54_4
  exact primesIn_join_checked (a := 147207) (b := 147407) (c := 148913)
    (xs := segment54_4) (ys := primes54_5) (by decide) (by decide)
    segment54_4_eq primes54_5_eq

private def primes54_3 : List ℕ := segment54_3 ++ primes54_4

private theorem primes54_3_eq : primesIn 147007 148913 = primes54_3 := by
  unfold primes54_3
  exact primesIn_join_checked (a := 147007) (b := 147207) (c := 148913)
    (xs := segment54_3) (ys := primes54_4) (by decide) (by decide)
    segment54_3_eq primes54_4_eq

private def primes54_2 : List ℕ := segment54_2 ++ primes54_3

private theorem primes54_2_eq : primesIn 146807 148913 = primes54_2 := by
  unfold primes54_2
  exact primesIn_join_checked (a := 146807) (b := 147007) (c := 148913)
    (xs := segment54_2) (ys := primes54_3) (by decide) (by decide)
    segment54_2_eq primes54_3_eq

private def primes54_1 : List ℕ := segment54_1 ++ primes54_2

private theorem primes54_1_eq : primesIn 146607 148913 = primes54_1 := by
  unfold primes54_1
  exact primesIn_join_checked (a := 146607) (b := 146807) (c := 148913)
    (xs := segment54_1) (ys := primes54_2) (by decide) (by decide)
    segment54_1_eq primes54_2_eq

private def primes54_0 : List ℕ := segment54_0 ++ primes54_1

private theorem primes54_0_eq : primesIn 146407 148913 = primes54_0 := by
  unfold primes54_0
  exact primesIn_join_checked (a := 146407) (b := 146607) (c := 148913)
    (xs := segment54_0) (ys := primes54_1) (by decide) (by decide)
    segment54_0_eq primes54_1_eq

private def lengths54 : List ℕ := [3, 1, 1, 1, 4, 2, 1, 1, 3, 2, 4, 1, 1, 2, 2, 2, 1, 5, 2, 2, 2, 1, 4, 1, 2, 1, 5, 2, 1, 1, 1, 1, 5, 2, 4, 2, 4, 1, 5, 3, 2, 1, 1, 4, 1, 1, 3, 1, 1, 3, 1, 2, 1, 2, 7, 1, 1, 3, 1, 1, 1, 1, 1, 1, 2, 4, 1, 1, 5, 1, 4, 1, 2, 1, 2, 2, 2, 2, 3, 2, 1, 2, 1, 1, 2, 2, 1, 2, 1, 3, 3, 2, 4, 1, 1, 3, 1, 1, 5, 1]

theorem clusterBlock54 :
    VerifiedClusterBlock ⟨5200, 146407, some 146389⟩ ⟨5300, 148913, some 148891⟩ := by
  refine ⟨primes54_0, lengths54, primes54_0_eq, ?_, by decide +kernel⟩
  exact (encodedLengths_eq 5200 100 (by decide) (by decide +kernel)).trans (by decide +kernel)
