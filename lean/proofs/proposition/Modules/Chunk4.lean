import Blocks

private def segment20_0 : List ℕ := [51787, 51797, 51803, 51817, 51827, 51829, 51839, 51853, 51859, 51869, 51871, 51893, 51899, 51907, 51913, 51929, 51941, 51949, 51971, 51973, 51977]

private theorem segment20_0_eq : primesIn 51787 51987 = segment20_0 := by decide +kernel

private def segment20_1 : List ℕ := [51991, 52009, 52021, 52027, 52051, 52057, 52067, 52069, 52081, 52103, 52121, 52127, 52147, 52153, 52163, 52177, 52181, 52183]

private theorem segment20_1_eq : primesIn 51987 52187 = segment20_1 := by decide +kernel

private def segment20_2 : List ℕ := [52189, 52201, 52223, 52237, 52249, 52253, 52259, 52267, 52289, 52291, 52301, 52313, 52321, 52361, 52363, 52369, 52379]

private theorem segment20_2_eq : primesIn 52187 52387 = segment20_2 := by decide +kernel

private def segment20_3 : List ℕ := [52387, 52391, 52433, 52453, 52457, 52489, 52501, 52511, 52517, 52529, 52541, 52543, 52553, 52561, 52567, 52571, 52579, 52583]

private theorem segment20_3_eq : primesIn 52387 52587 = segment20_3 := by decide +kernel

private def segment20_4 : List ℕ := [52609, 52627, 52631, 52639, 52667, 52673, 52691, 52697, 52709, 52711, 52721, 52727, 52733, 52747, 52757, 52769, 52783]

private theorem segment20_4_eq : primesIn 52587 52787 = segment20_4 := by decide +kernel

private def segment20_5 : List ℕ := [52807, 52813, 52817, 52837, 52859, 52861, 52879, 52883, 52889, 52901, 52903, 52919, 52937, 52951, 52957, 52963, 52967, 52973, 52981]

private theorem segment20_5_eq : primesIn 52787 52987 = segment20_5 := by decide +kernel

private def segment20_6 : List ℕ := [52999, 53003, 53017, 53047, 53051, 53069, 53077, 53087, 53089, 53093, 53101, 53113, 53117, 53129, 53147, 53149, 53161, 53171, 53173]

private theorem segment20_6_eq : primesIn 52987 53187 = segment20_6 := by decide +kernel

private def segment20_7 : List ℕ := [53189, 53197, 53201, 53231, 53233, 53239, 53267, 53269, 53279, 53281, 53299, 53309, 53323, 53327, 53353, 53359, 53377, 53381]

private theorem segment20_7_eq : primesIn 53187 53387 = segment20_7 := by decide +kernel

private def segment20_8 : List ℕ := [53401, 53407, 53411, 53419, 53437, 53441, 53453, 53479, 53503, 53507, 53527, 53549, 53551, 53569]

private theorem segment20_8_eq : primesIn 53387 53587 = segment20_8 := by decide +kernel

private def segment20_9 : List ℕ := [53591, 53593, 53597, 53609, 53611, 53617, 53623, 53629, 53633, 53639, 53653, 53657, 53681, 53693, 53699, 53717, 53719, 53731, 53759, 53773, 53777, 53783]

private theorem segment20_9_eq : primesIn 53587 53787 = segment20_9 := by decide +kernel

private def segment20_10 : List ℕ := [53791, 53813, 53819, 53831, 53849, 53857, 53861, 53881, 53887, 53891, 53897, 53899, 53917, 53923, 53927, 53939, 53951, 53959]

private theorem segment20_10_eq : primesIn 53787 53987 = segment20_10 := by decide +kernel

private def segment20_11 : List ℕ := [53987, 53993, 54001, 54011, 54013, 54037, 54049, 54059, 54083, 54091, 54101, 54121, 54133, 54139, 54151, 54163, 54167, 54181]

private theorem segment20_11_eq : primesIn 53987 54187 = segment20_11 := by decide +kernel

private def segment20_12 : List ℕ := [54193, 54217, 54251, 54269, 54277, 54287, 54293, 54311, 54319, 54323, 54331, 54347, 54361, 54367, 54371, 54377]

private theorem segment20_12_eq : primesIn 54187 54387 = segment20_12 := by decide +kernel

private def segment20_13 : List ℕ := []

private theorem segment20_13_eq : primesIn 54387 54401 = segment20_13 := by decide +kernel

private def primes20_13 : List ℕ := segment20_13

private theorem primes20_13_eq : primesIn 54387 54401 = primes20_13 :=
  segment20_13_eq

private def primes20_12 : List ℕ := segment20_12 ++ primes20_13

private theorem primes20_12_eq : primesIn 54187 54401 = primes20_12 := by
  unfold primes20_12
  exact primesIn_join_checked (a := 54187) (b := 54387) (c := 54401)
    (xs := segment20_12) (ys := primes20_13) (by decide) (by decide)
    segment20_12_eq primes20_13_eq

private def primes20_11 : List ℕ := segment20_11 ++ primes20_12

private theorem primes20_11_eq : primesIn 53987 54401 = primes20_11 := by
  unfold primes20_11
  exact primesIn_join_checked (a := 53987) (b := 54187) (c := 54401)
    (xs := segment20_11) (ys := primes20_12) (by decide) (by decide)
    segment20_11_eq primes20_12_eq

private def primes20_10 : List ℕ := segment20_10 ++ primes20_11

private theorem primes20_10_eq : primesIn 53787 54401 = primes20_10 := by
  unfold primes20_10
  exact primesIn_join_checked (a := 53787) (b := 53987) (c := 54401)
    (xs := segment20_10) (ys := primes20_11) (by decide) (by decide)
    segment20_10_eq primes20_11_eq

private def primes20_9 : List ℕ := segment20_9 ++ primes20_10

private theorem primes20_9_eq : primesIn 53587 54401 = primes20_9 := by
  unfold primes20_9
  exact primesIn_join_checked (a := 53587) (b := 53787) (c := 54401)
    (xs := segment20_9) (ys := primes20_10) (by decide) (by decide)
    segment20_9_eq primes20_10_eq

private def primes20_8 : List ℕ := segment20_8 ++ primes20_9

private theorem primes20_8_eq : primesIn 53387 54401 = primes20_8 := by
  unfold primes20_8
  exact primesIn_join_checked (a := 53387) (b := 53587) (c := 54401)
    (xs := segment20_8) (ys := primes20_9) (by decide) (by decide)
    segment20_8_eq primes20_9_eq

private def primes20_7 : List ℕ := segment20_7 ++ primes20_8

private theorem primes20_7_eq : primesIn 53187 54401 = primes20_7 := by
  unfold primes20_7
  exact primesIn_join_checked (a := 53187) (b := 53387) (c := 54401)
    (xs := segment20_7) (ys := primes20_8) (by decide) (by decide)
    segment20_7_eq primes20_8_eq

private def primes20_6 : List ℕ := segment20_6 ++ primes20_7

private theorem primes20_6_eq : primesIn 52987 54401 = primes20_6 := by
  unfold primes20_6
  exact primesIn_join_checked (a := 52987) (b := 53187) (c := 54401)
    (xs := segment20_6) (ys := primes20_7) (by decide) (by decide)
    segment20_6_eq primes20_7_eq

private def primes20_5 : List ℕ := segment20_5 ++ primes20_6

private theorem primes20_5_eq : primesIn 52787 54401 = primes20_5 := by
  unfold primes20_5
  exact primesIn_join_checked (a := 52787) (b := 52987) (c := 54401)
    (xs := segment20_5) (ys := primes20_6) (by decide) (by decide)
    segment20_5_eq primes20_6_eq

private def primes20_4 : List ℕ := segment20_4 ++ primes20_5

private theorem primes20_4_eq : primesIn 52587 54401 = primes20_4 := by
  unfold primes20_4
  exact primesIn_join_checked (a := 52587) (b := 52787) (c := 54401)
    (xs := segment20_4) (ys := primes20_5) (by decide) (by decide)
    segment20_4_eq primes20_5_eq

private def primes20_3 : List ℕ := segment20_3 ++ primes20_4

private theorem primes20_3_eq : primesIn 52387 54401 = primes20_3 := by
  unfold primes20_3
  exact primesIn_join_checked (a := 52387) (b := 52587) (c := 54401)
    (xs := segment20_3) (ys := primes20_4) (by decide) (by decide)
    segment20_3_eq primes20_4_eq

private def primes20_2 : List ℕ := segment20_2 ++ primes20_3

private theorem primes20_2_eq : primesIn 52187 54401 = primes20_2 := by
  unfold primes20_2
  exact primesIn_join_checked (a := 52187) (b := 52387) (c := 54401)
    (xs := segment20_2) (ys := primes20_3) (by decide) (by decide)
    segment20_2_eq primes20_3_eq

private def primes20_1 : List ℕ := segment20_1 ++ primes20_2

private theorem primes20_1_eq : primesIn 51987 54401 = primes20_1 := by
  unfold primes20_1
  exact primesIn_join_checked (a := 51987) (b := 52187) (c := 54401)
    (xs := segment20_1) (ys := primes20_2) (by decide) (by decide)
    segment20_1_eq primes20_2_eq

private def primes20_0 : List ℕ := segment20_0 ++ primes20_1

private theorem primes20_0_eq : primesIn 51787 54401 = primes20_0 := by
  unfold primes20_0
  exact primesIn_join_checked (a := 51787) (b := 51987) (c := 54401)
    (xs := segment20_0) (ys := primes20_1) (by decide) (by decide)
    segment20_0_eq primes20_1_eq

private def lengths20 : List ℕ := [3, 4, 4, 4, 1, 2, 3, 1, 1, 2, 4, 1, 1, 2, 3, 4, 1, 1, 1, 4, 3, 2, 6, 1, 2, 1, 3, 1, 8, 1, 3, 2, 2, 5, 2, 1, 1, 3, 1, 2, 3, 2, 1, 1, 6, 2, 1, 2, 6, 2, 1, 2, 3, 3, 3, 4, 2, 2, 2, 2, 4, 2, 1, 1, 2, 1, 2, 1, 3, 7, 2, 1, 2, 2, 1, 1, 4, 2, 1, 3, 5, 3, 1, 2, 5, 1, 2, 3, 1, 2, 1, 2, 1, 1, 1, 1, 4, 4, 1, 4]

theorem clusterBlock20 :
    VerifiedClusterBlock ⟨1800, 51787, some 51769⟩ ⟨1900, 54401, some 54377⟩ := by
  refine ⟨primes20_0, lengths20, primes20_0_eq, ?_, by decide +kernel⟩
  exact (encodedLengths_eq 1800 100 (by decide) (by decide +kernel)).trans (by decide +kernel)

private def segment21_0 : List ℕ := [54401, 54403, 54409, 54413, 54419, 54421, 54437, 54443, 54449, 54469, 54493, 54497, 54499, 54503, 54517, 54521, 54539, 54541, 54547, 54559, 54563, 54577, 54581, 54583]

private theorem segment21_0_eq : primesIn 54401 54601 = segment21_0 := by decide +kernel

private def segment21_1 : List ℕ := [54601, 54617, 54623, 54629, 54631, 54647, 54667, 54673, 54679, 54709, 54713, 54721, 54727, 54751, 54767, 54773, 54779, 54787, 54799]

private theorem segment21_1_eq : primesIn 54601 54801 = segment21_1 := by decide +kernel

private def segment21_2 : List ℕ := [54829, 54833, 54851, 54869, 54877, 54881, 54907, 54917, 54919, 54941, 54949, 54959, 54973, 54979, 54983]

private theorem segment21_2_eq : primesIn 54801 55001 = segment21_2 := by decide +kernel

private def segment21_3 : List ℕ := [55001, 55009, 55021, 55049, 55051, 55057, 55061, 55073, 55079, 55103, 55109, 55117, 55127, 55147, 55163, 55171]

private theorem segment21_3_eq : primesIn 55001 55201 = segment21_3 := by decide +kernel

private def segment21_4 : List ℕ := [55201, 55207, 55213, 55217, 55219, 55229, 55243, 55249, 55259, 55291, 55313, 55331, 55333, 55337, 55339, 55343, 55351, 55373, 55381, 55399]

private theorem segment21_4_eq : primesIn 55201 55401 = segment21_4 := by decide +kernel

private def segment21_5 : List ℕ := [55411, 55439, 55441, 55457, 55469, 55487, 55501, 55511, 55529, 55541, 55547, 55579, 55589]

private theorem segment21_5_eq : primesIn 55401 55601 = segment21_5 := by decide +kernel

private def segment21_6 : List ℕ := [55603, 55609, 55619, 55621, 55631, 55633, 55639, 55661, 55663, 55667, 55673, 55681, 55691, 55697, 55711, 55717, 55721, 55733, 55763, 55787, 55793, 55799]

private theorem segment21_6_eq : primesIn 55601 55801 = segment21_6 := by decide +kernel

private def segment21_7 : List ℕ := [55807, 55813, 55817, 55819, 55823, 55829, 55837, 55843, 55849, 55871, 55889, 55897, 55901, 55903, 55921, 55927, 55931, 55933, 55949, 55967, 55987, 55997]

private theorem segment21_7_eq : primesIn 55801 56001 = segment21_7 := by decide +kernel

private def segment21_8 : List ℕ := [56003, 56009, 56039, 56041, 56053, 56081, 56087, 56093, 56099, 56101, 56113, 56123, 56131, 56149, 56167, 56171, 56179, 56197]

private theorem segment21_8_eq : primesIn 56001 56201 = segment21_8 := by decide +kernel

private def segment21_9 : List ℕ := [56207, 56209, 56237, 56239, 56249, 56263, 56267, 56269, 56299, 56311, 56333, 56359, 56369, 56377, 56383, 56393]

private theorem segment21_9_eq : primesIn 56201 56401 = segment21_9 := by decide +kernel

private def segment21_10 : List ℕ := [56401, 56417, 56431, 56437, 56443, 56453, 56467, 56473, 56477, 56479, 56489, 56501, 56503, 56509, 56519, 56527, 56531, 56533, 56543, 56569, 56591, 56597, 56599]

private theorem segment21_10_eq : primesIn 56401 56601 = segment21_10 := by decide +kernel

private def segment21_11 : List ℕ := [56611, 56629, 56633, 56659, 56663, 56671, 56681, 56687, 56701, 56711, 56713, 56731, 56737, 56747, 56767, 56773, 56779, 56783]

private theorem segment21_11_eq : primesIn 56601 56801 = segment21_11 := by decide +kernel

private def segment21_12 : List ℕ := [56807, 56809, 56813, 56821, 56827, 56843, 56857, 56873, 56891, 56893, 56897, 56909, 56911, 56921, 56923, 56929, 56941, 56951, 56957, 56963, 56983, 56989, 56993, 56999]

private theorem segment21_12_eq : primesIn 56801 57001 = segment21_12 := by decide +kernel

private def segment21_13 : List ℕ := [57037, 57041, 57047, 57059, 57073, 57077, 57089, 57097, 57107, 57119, 57131, 57139, 57143, 57149, 57163, 57173, 57179, 57191, 57193]

private theorem segment21_13_eq : primesIn 57001 57201 = segment21_13 := by decide +kernel

private def segment21_14 : List ℕ := [57203, 57221, 57223, 57241, 57251, 57259, 57269, 57271]

private theorem segment21_14_eq : primesIn 57201 57283 = segment21_14 := by decide +kernel

private def primes21_14 : List ℕ := segment21_14

private theorem primes21_14_eq : primesIn 57201 57283 = primes21_14 :=
  segment21_14_eq

private def primes21_13 : List ℕ := segment21_13 ++ primes21_14

private theorem primes21_13_eq : primesIn 57001 57283 = primes21_13 := by
  unfold primes21_13
  exact primesIn_join_checked (a := 57001) (b := 57201) (c := 57283)
    (xs := segment21_13) (ys := primes21_14) (by decide) (by decide)
    segment21_13_eq primes21_14_eq

private def primes21_12 : List ℕ := segment21_12 ++ primes21_13

private theorem primes21_12_eq : primesIn 56801 57283 = primes21_12 := by
  unfold primes21_12
  exact primesIn_join_checked (a := 56801) (b := 57001) (c := 57283)
    (xs := segment21_12) (ys := primes21_13) (by decide) (by decide)
    segment21_12_eq primes21_13_eq

private def primes21_11 : List ℕ := segment21_11 ++ primes21_12

private theorem primes21_11_eq : primesIn 56601 57283 = primes21_11 := by
  unfold primes21_11
  exact primesIn_join_checked (a := 56601) (b := 56801) (c := 57283)
    (xs := segment21_11) (ys := primes21_12) (by decide) (by decide)
    segment21_11_eq primes21_12_eq

private def primes21_10 : List ℕ := segment21_10 ++ primes21_11

private theorem primes21_10_eq : primesIn 56401 57283 = primes21_10 := by
  unfold primes21_10
  exact primesIn_join_checked (a := 56401) (b := 56601) (c := 57283)
    (xs := segment21_10) (ys := primes21_11) (by decide) (by decide)
    segment21_10_eq primes21_11_eq

private def primes21_9 : List ℕ := segment21_9 ++ primes21_10

private theorem primes21_9_eq : primesIn 56201 57283 = primes21_9 := by
  unfold primes21_9
  exact primesIn_join_checked (a := 56201) (b := 56401) (c := 57283)
    (xs := segment21_9) (ys := primes21_10) (by decide) (by decide)
    segment21_9_eq primes21_10_eq

private def primes21_8 : List ℕ := segment21_8 ++ primes21_9

private theorem primes21_8_eq : primesIn 56001 57283 = primes21_8 := by
  unfold primes21_8
  exact primesIn_join_checked (a := 56001) (b := 56201) (c := 57283)
    (xs := segment21_8) (ys := primes21_9) (by decide) (by decide)
    segment21_8_eq primes21_9_eq

private def primes21_7 : List ℕ := segment21_7 ++ primes21_8

private theorem primes21_7_eq : primesIn 55801 57283 = primes21_7 := by
  unfold primes21_7
  exact primesIn_join_checked (a := 55801) (b := 56001) (c := 57283)
    (xs := segment21_7) (ys := primes21_8) (by decide) (by decide)
    segment21_7_eq primes21_8_eq

private def primes21_6 : List ℕ := segment21_6 ++ primes21_7

private theorem primes21_6_eq : primesIn 55601 57283 = primes21_6 := by
  unfold primes21_6
  exact primesIn_join_checked (a := 55601) (b := 55801) (c := 57283)
    (xs := segment21_6) (ys := primes21_7) (by decide) (by decide)
    segment21_6_eq primes21_7_eq

private def primes21_5 : List ℕ := segment21_5 ++ primes21_6

private theorem primes21_5_eq : primesIn 55401 57283 = primes21_5 := by
  unfold primes21_5
  exact primesIn_join_checked (a := 55401) (b := 55601) (c := 57283)
    (xs := segment21_5) (ys := primes21_6) (by decide) (by decide)
    segment21_5_eq primes21_6_eq

private def primes21_4 : List ℕ := segment21_4 ++ primes21_5

private theorem primes21_4_eq : primesIn 55201 57283 = primes21_4 := by
  unfold primes21_4
  exact primesIn_join_checked (a := 55201) (b := 55401) (c := 57283)
    (xs := segment21_4) (ys := primes21_5) (by decide) (by decide)
    segment21_4_eq primes21_5_eq

private def primes21_3 : List ℕ := segment21_3 ++ primes21_4

private theorem primes21_3_eq : primesIn 55001 57283 = primes21_3 := by
  unfold primes21_3
  exact primesIn_join_checked (a := 55001) (b := 55201) (c := 57283)
    (xs := segment21_3) (ys := primes21_4) (by decide) (by decide)
    segment21_3_eq primes21_4_eq

private def primes21_2 : List ℕ := segment21_2 ++ primes21_3

private theorem primes21_2_eq : primesIn 54801 57283 = primes21_2 := by
  unfold primes21_2
  exact primesIn_join_checked (a := 54801) (b := 55001) (c := 57283)
    (xs := segment21_2) (ys := primes21_3) (by decide) (by decide)
    segment21_2_eq primes21_3_eq

private def primes21_1 : List ℕ := segment21_1 ++ primes21_2

private theorem primes21_1_eq : primesIn 54601 57283 = primes21_1 := by
  unfold primes21_1
  exact primesIn_join_checked (a := 54601) (b := 54801) (c := 57283)
    (xs := segment21_1) (ys := primes21_2) (by decide) (by decide)
    segment21_1_eq primes21_2_eq

private def primes21_0 : List ℕ := segment21_0 ++ primes21_1

private theorem primes21_0_eq : primesIn 54401 57283 = primes21_0 := by
  unfold primes21_0
  exact primesIn_join_checked (a := 54401) (b := 54601) (c := 57283)
    (xs := segment21_0) (ys := primes21_1) (by decide) (by decide)
    segment21_0_eq primes21_1_eq

private def lengths21 : List ℕ := [6, 3, 1, 4, 2, 3, 2, 3, 1, 4, 1, 3, 4, 1, 4, 1, 2, 1, 3, 3, 3, 3, 2, 1, 4, 2, 4, 1, 2, 6, 3, 1, 1, 6, 2, 1, 1, 2, 1, 1, 1, 2, 1, 2, 2, 7, 7, 3, 1, 1, 12, 1, 4, 4, 1, 1, 4, 2, 1, 5, 3, 1, 3, 3, 3, 3, 1, 1, 1, 6, 1, 4, 5, 8, 1, 3, 1, 2, 5, 3, 3, 4, 5, 1, 1, 1, 3, 5, 4, 4, 3, 1, 2, 3, 1, 4, 3, 3, 2, 5]

theorem clusterBlock21 :
    VerifiedClusterBlock ⟨1900, 54401, some 54377⟩ ⟨2000, 57283, some 57271⟩ := by
  refine ⟨primes21_0, lengths21, primes21_0_eq, ?_, by decide +kernel⟩
  exact (encodedLengths_eq 1900 100 (by decide) (by decide +kernel)).trans (by decide +kernel)

private def segment22_0 : List ℕ := [57283, 57287, 57301, 57329, 57331, 57347, 57349, 57367, 57373, 57383, 57389, 57397, 57413, 57427, 57457, 57467]

private theorem segment22_0_eq : primesIn 57283 57483 = segment22_0 := by decide +kernel

private def segment22_1 : List ℕ := [57487, 57493, 57503, 57527, 57529, 57557, 57559, 57571, 57587, 57593, 57601, 57637, 57641, 57649, 57653, 57667, 57679]

private theorem segment22_1_eq : primesIn 57483 57683 = segment22_1 := by decide +kernel

private def segment22_2 : List ℕ := [57689, 57697, 57709, 57713, 57719, 57727, 57731, 57737, 57751, 57773, 57781, 57787, 57791, 57793, 57803, 57809, 57829, 57839, 57847, 57853, 57859, 57881]

private theorem segment22_2_eq : primesIn 57683 57883 = segment22_2 := by decide +kernel

private def segment22_3 : List ℕ := [57899, 57901, 57917, 57923, 57943, 57947, 57973, 57977, 57991, 58013, 58027, 58031, 58043, 58049, 58057, 58061, 58067, 58073]

private theorem segment22_3_eq : primesIn 57883 58083 = segment22_3 := by decide +kernel

private def segment22_4 : List ℕ := [58099, 58109, 58111, 58129, 58147, 58151, 58153, 58169, 58171, 58189, 58193, 58199, 58207, 58211, 58217, 58229, 58231, 58237, 58243, 58271]

private theorem segment22_4_eq : primesIn 58083 58283 = segment22_4 := by decide +kernel

private def segment22_5 : List ℕ := [58309, 58313, 58321, 58337, 58363, 58367, 58369, 58379, 58391, 58393, 58403, 58411, 58417, 58427, 58439, 58441, 58451, 58453, 58477, 58481]

private theorem segment22_5_eq : primesIn 58283 58483 = segment22_5 := by decide +kernel

private def segment22_6 : List ℕ := [58511, 58537, 58543, 58549, 58567, 58573, 58579, 58601, 58603, 58613, 58631, 58657, 58661, 58679]

private theorem segment22_6_eq : primesIn 58483 58683 = segment22_6 := by decide +kernel

private def segment22_7 : List ℕ := [58687, 58693, 58699, 58711, 58727, 58733, 58741, 58757, 58763, 58771, 58787, 58789, 58831]

private theorem segment22_7_eq : primesIn 58683 58883 = segment22_7 := by decide +kernel

private def segment22_8 : List ℕ := [58889, 58897, 58901, 58907, 58909, 58913, 58921, 58937, 58943, 58963, 58967, 58979, 58991, 58997, 59009, 59011, 59021, 59023, 59029, 59051, 59053, 59063, 59069, 59077]

private theorem segment22_8_eq : primesIn 58883 59083 = segment22_8 := by decide +kernel

private def segment22_9 : List ℕ := [59083, 59093, 59107, 59113, 59119, 59123, 59141, 59149, 59159, 59167, 59183, 59197, 59207, 59209, 59219, 59221, 59233, 59239, 59243, 59263, 59273, 59281]

private theorem segment22_9_eq : primesIn 59083 59283 = segment22_9 := by decide +kernel

private def segment22_10 : List ℕ := [59333, 59341, 59351, 59357, 59359, 59369, 59377, 59387, 59393, 59399, 59407, 59417, 59419, 59441, 59443, 59447, 59453, 59467, 59471, 59473]

private theorem segment22_10_eq : primesIn 59283 59483 = segment22_10 := by decide +kernel

private def segment22_11 : List ℕ := [59497, 59509, 59513, 59539, 59557, 59561, 59567, 59581, 59611, 59617, 59621, 59627, 59629, 59651, 59659, 59663, 59669, 59671]

private theorem segment22_11_eq : primesIn 59483 59683 = segment22_11 := by decide +kernel

private def segment22_12 : List ℕ := [59693, 59699, 59707, 59723, 59729, 59743, 59747, 59753, 59771, 59779, 59791, 59797, 59809, 59833, 59863, 59879]

private theorem segment22_12_eq : primesIn 59683 59883 = segment22_12 := by decide +kernel

private def segment22_13 : List ℕ := [59887, 59921, 59929, 59951, 59957, 59971, 59981, 59999, 60013, 60017, 60029, 60037, 60041, 60077]

private theorem segment22_13_eq : primesIn 59883 60083 = segment22_13 := by decide +kernel

private def segment22_14 : List ℕ := [60083, 60089, 60091, 60101, 60103, 60107, 60127, 60133, 60139, 60149, 60161, 60167, 60169, 60209, 60217, 60223, 60251, 60257, 60259, 60271]

private theorem segment22_14_eq : primesIn 60083 60283 = segment22_14 := by decide +kernel

private def segment22_15 : List ℕ := [60289, 60293, 60317]

private theorem segment22_15_eq : primesIn 60283 60331 = segment22_15 := by decide +kernel

private def primes22_15 : List ℕ := segment22_15

private theorem primes22_15_eq : primesIn 60283 60331 = primes22_15 :=
  segment22_15_eq

private def primes22_14 : List ℕ := segment22_14 ++ primes22_15

private theorem primes22_14_eq : primesIn 60083 60331 = primes22_14 := by
  unfold primes22_14
  exact primesIn_join_checked (a := 60083) (b := 60283) (c := 60331)
    (xs := segment22_14) (ys := primes22_15) (by decide) (by decide)
    segment22_14_eq primes22_15_eq

private def primes22_13 : List ℕ := segment22_13 ++ primes22_14

private theorem primes22_13_eq : primesIn 59883 60331 = primes22_13 := by
  unfold primes22_13
  exact primesIn_join_checked (a := 59883) (b := 60083) (c := 60331)
    (xs := segment22_13) (ys := primes22_14) (by decide) (by decide)
    segment22_13_eq primes22_14_eq

private def primes22_12 : List ℕ := segment22_12 ++ primes22_13

private theorem primes22_12_eq : primesIn 59683 60331 = primes22_12 := by
  unfold primes22_12
  exact primesIn_join_checked (a := 59683) (b := 59883) (c := 60331)
    (xs := segment22_12) (ys := primes22_13) (by decide) (by decide)
    segment22_12_eq primes22_13_eq

private def primes22_11 : List ℕ := segment22_11 ++ primes22_12

private theorem primes22_11_eq : primesIn 59483 60331 = primes22_11 := by
  unfold primes22_11
  exact primesIn_join_checked (a := 59483) (b := 59683) (c := 60331)
    (xs := segment22_11) (ys := primes22_12) (by decide) (by decide)
    segment22_11_eq primes22_12_eq

private def primes22_10 : List ℕ := segment22_10 ++ primes22_11

private theorem primes22_10_eq : primesIn 59283 60331 = primes22_10 := by
  unfold primes22_10
  exact primesIn_join_checked (a := 59283) (b := 59483) (c := 60331)
    (xs := segment22_10) (ys := primes22_11) (by decide) (by decide)
    segment22_10_eq primes22_11_eq

private def primes22_9 : List ℕ := segment22_9 ++ primes22_10

private theorem primes22_9_eq : primesIn 59083 60331 = primes22_9 := by
  unfold primes22_9
  exact primesIn_join_checked (a := 59083) (b := 59283) (c := 60331)
    (xs := segment22_9) (ys := primes22_10) (by decide) (by decide)
    segment22_9_eq primes22_10_eq

private def primes22_8 : List ℕ := segment22_8 ++ primes22_9

private theorem primes22_8_eq : primesIn 58883 60331 = primes22_8 := by
  unfold primes22_8
  exact primesIn_join_checked (a := 58883) (b := 59083) (c := 60331)
    (xs := segment22_8) (ys := primes22_9) (by decide) (by decide)
    segment22_8_eq primes22_9_eq

private def primes22_7 : List ℕ := segment22_7 ++ primes22_8

private theorem primes22_7_eq : primesIn 58683 60331 = primes22_7 := by
  unfold primes22_7
  exact primesIn_join_checked (a := 58683) (b := 58883) (c := 60331)
    (xs := segment22_7) (ys := primes22_8) (by decide) (by decide)
    segment22_7_eq primes22_8_eq

private def primes22_6 : List ℕ := segment22_6 ++ primes22_7

private theorem primes22_6_eq : primesIn 58483 60331 = primes22_6 := by
  unfold primes22_6
  exact primesIn_join_checked (a := 58483) (b := 58683) (c := 60331)
    (xs := segment22_6) (ys := primes22_7) (by decide) (by decide)
    segment22_6_eq primes22_7_eq

private def primes22_5 : List ℕ := segment22_5 ++ primes22_6

private theorem primes22_5_eq : primesIn 58283 60331 = primes22_5 := by
  unfold primes22_5
  exact primesIn_join_checked (a := 58283) (b := 58483) (c := 60331)
    (xs := segment22_5) (ys := primes22_6) (by decide) (by decide)
    segment22_5_eq primes22_6_eq

private def primes22_4 : List ℕ := segment22_4 ++ primes22_5

private theorem primes22_4_eq : primesIn 58083 60331 = primes22_4 := by
  unfold primes22_4
  exact primesIn_join_checked (a := 58083) (b := 58283) (c := 60331)
    (xs := segment22_4) (ys := primes22_5) (by decide) (by decide)
    segment22_4_eq primes22_5_eq

private def primes22_3 : List ℕ := segment22_3 ++ primes22_4

private theorem primes22_3_eq : primesIn 57883 60331 = primes22_3 := by
  unfold primes22_3
  exact primesIn_join_checked (a := 57883) (b := 58083) (c := 60331)
    (xs := segment22_3) (ys := primes22_4) (by decide) (by decide)
    segment22_3_eq primes22_4_eq

private def primes22_2 : List ℕ := segment22_2 ++ primes22_3

private theorem primes22_2_eq : primesIn 57683 60331 = primes22_2 := by
  unfold primes22_2
  exact primesIn_join_checked (a := 57683) (b := 57883) (c := 60331)
    (xs := segment22_2) (ys := primes22_3) (by decide) (by decide)
    segment22_2_eq primes22_3_eq

private def primes22_1 : List ℕ := segment22_1 ++ primes22_2

private theorem primes22_1_eq : primesIn 57483 60331 = primes22_1 := by
  unfold primes22_1
  exact primesIn_join_checked (a := 57483) (b := 57683) (c := 60331)
    (xs := segment22_1) (ys := primes22_2) (by decide) (by decide)
    segment22_1_eq primes22_2_eq

private def primes22_0 : List ℕ := segment22_0 ++ primes22_1

private theorem primes22_0_eq : primesIn 57283 60331 = primes22_0 := by
  unfold primes22_0
  exact primesIn_join_checked (a := 57283) (b := 57483) (c := 60331)
    (xs := segment22_0) (ys := primes22_1) (by decide) (by decide)
    segment22_0_eq primes22_1_eq

private def lengths22 : List ℕ := [2, 1, 2, 2, 5, 1, 1, 2, 3, 2, 2, 1, 3, 4, 1, 3, 6, 1, 7, 5, 1, 2, 2, 2, 2, 1, 1, 2, 6, 3, 1, 3, 2, 6, 4, 1, 3, 1, 4, 6, 4, 2, 1, 3, 3, 3, 1, 2, 4, 1, 3, 3, 2, 1, 7, 2, 2, 1, 2, 5, 7, 4, 4, 1, 5, 3, 3, 13, 4, 3, 1, 2, 1, 3, 1, 5, 5, 3, 2, 3, 2, 2, 1, 1, 1, 2, 2, 2, 2, 1, 2, 3, 7, 4, 3, 3, 3, 1, 2, 1]

theorem clusterBlock22 :
    VerifiedClusterBlock ⟨2000, 57283, some 57271⟩ ⟨2100, 60331, some 60317⟩ := by
  refine ⟨primes22_0, lengths22, primes22_0_eq, ?_, by decide +kernel⟩
  exact (encodedLengths_eq 2000 100 (by decide) (by decide +kernel)).trans (by decide +kernel)

private def segment23_0 : List ℕ := [60331, 60337, 60343, 60353, 60373, 60383, 60397, 60413, 60427, 60443, 60449, 60457, 60493, 60497, 60509, 60521, 60527]

private theorem segment23_0_eq : primesIn 60331 60531 = segment23_0 := by decide +kernel

private def segment23_1 : List ℕ := [60539, 60589, 60601, 60607, 60611, 60617, 60623, 60631, 60637, 60647, 60649, 60659, 60661, 60679, 60689, 60703, 60719, 60727]

private theorem segment23_1_eq : primesIn 60531 60731 = segment23_1 := by decide +kernel

private def segment23_2 : List ℕ := [60733, 60737, 60757, 60761, 60763, 60773, 60779, 60793, 60811, 60821, 60859, 60869, 60887, 60889, 60899, 60901, 60913, 60917, 60919, 60923]

private theorem segment23_2_eq : primesIn 60731 60931 = segment23_2 := by decide +kernel

private def segment23_3 : List ℕ := [60937, 60943, 60953, 60961, 61001, 61007, 61027, 61031, 61043, 61051, 61057, 61091, 61099, 61121, 61129]

private theorem segment23_3_eq : primesIn 60931 61131 = segment23_3 := by decide +kernel

private def segment23_4 : List ℕ := [61141, 61151, 61153, 61169, 61211, 61223, 61231, 61253, 61261, 61283, 61291, 61297]

private theorem segment23_4_eq : primesIn 61131 61331 = segment23_4 := by decide +kernel

private def segment23_5 : List ℕ := [61331, 61333, 61339, 61343, 61357, 61363, 61379, 61381, 61403, 61409, 61417, 61441, 61463, 61469, 61471, 61483, 61487, 61493, 61507, 61511, 61519]

private theorem segment23_5_eq : primesIn 61331 61531 = segment23_5 := by decide +kernel

private def segment23_6 : List ℕ := [61543, 61547, 61553, 61559, 61561, 61583, 61603, 61609, 61613, 61627, 61631, 61637, 61643, 61651, 61657, 61667, 61673, 61681, 61687, 61703, 61717, 61723, 61729]

private theorem segment23_6_eq : primesIn 61531 61731 = segment23_6 := by decide +kernel

private def segment23_7 : List ℕ := [61751, 61757, 61781, 61813, 61819, 61837, 61843, 61861, 61871, 61879, 61909, 61927]

private theorem segment23_7_eq : primesIn 61731 61931 = segment23_7 := by decide +kernel

private def segment23_8 : List ℕ := [61933, 61949, 61961, 61967, 61979, 61981, 61987, 61991, 62003, 62011, 62017, 62039, 62047, 62053, 62057, 62071, 62081, 62099, 62119, 62129]

private theorem segment23_8_eq : primesIn 61931 62131 = segment23_8 := by decide +kernel

private def segment23_9 : List ℕ := [62131, 62137, 62141, 62143, 62171, 62189, 62191, 62201, 62207, 62213, 62219, 62233, 62273, 62297, 62299, 62303, 62311, 62323, 62327]

private theorem segment23_9_eq : primesIn 62131 62331 = segment23_9 := by decide +kernel

private def segment23_10 : List ℕ := [62347, 62351, 62383, 62401, 62417, 62423, 62459, 62467, 62473, 62477, 62483, 62497, 62501, 62507]

private theorem segment23_10_eq : primesIn 62331 62531 = segment23_10 := by decide +kernel

private def segment23_11 : List ℕ := [62533, 62539, 62549, 62563, 62581, 62591, 62597, 62603, 62617, 62627, 62633, 62639, 62653, 62659, 62683, 62687, 62701, 62723]

private theorem segment23_11_eq : primesIn 62531 62731 = segment23_11 := by decide +kernel

private def segment23_12 : List ℕ := [62731, 62743, 62753, 62761, 62773, 62791, 62801, 62819, 62827, 62851, 62861, 62869, 62873, 62897, 62903, 62921, 62927, 62929]

private theorem segment23_12_eq : primesIn 62731 62931 = segment23_12 := by decide +kernel

private def segment23_13 : List ℕ := [62939, 62969, 62971, 62981, 62983, 62987, 62989, 63029, 63031, 63059, 63067, 63073, 63079, 63097, 63103, 63113, 63127]

private theorem segment23_13_eq : primesIn 62931 63131 = segment23_13 := by decide +kernel

private def segment23_14 : List ℕ := [63131, 63149, 63179, 63197, 63199, 63211, 63241, 63247, 63277, 63281]

private theorem segment23_14_eq : primesIn 63131 63299 = segment23_14 := by decide +kernel

private def primes23_14 : List ℕ := segment23_14

private theorem primes23_14_eq : primesIn 63131 63299 = primes23_14 :=
  segment23_14_eq

private def primes23_13 : List ℕ := segment23_13 ++ primes23_14

private theorem primes23_13_eq : primesIn 62931 63299 = primes23_13 := by
  unfold primes23_13
  exact primesIn_join_checked (a := 62931) (b := 63131) (c := 63299)
    (xs := segment23_13) (ys := primes23_14) (by decide) (by decide)
    segment23_13_eq primes23_14_eq

private def primes23_12 : List ℕ := segment23_12 ++ primes23_13

private theorem primes23_12_eq : primesIn 62731 63299 = primes23_12 := by
  unfold primes23_12
  exact primesIn_join_checked (a := 62731) (b := 62931) (c := 63299)
    (xs := segment23_12) (ys := primes23_13) (by decide) (by decide)
    segment23_12_eq primes23_13_eq

private def primes23_11 : List ℕ := segment23_11 ++ primes23_12

private theorem primes23_11_eq : primesIn 62531 63299 = primes23_11 := by
  unfold primes23_11
  exact primesIn_join_checked (a := 62531) (b := 62731) (c := 63299)
    (xs := segment23_11) (ys := primes23_12) (by decide) (by decide)
    segment23_11_eq primes23_12_eq

private def primes23_10 : List ℕ := segment23_10 ++ primes23_11

private theorem primes23_10_eq : primesIn 62331 63299 = primes23_10 := by
  unfold primes23_10
  exact primesIn_join_checked (a := 62331) (b := 62531) (c := 63299)
    (xs := segment23_10) (ys := primes23_11) (by decide) (by decide)
    segment23_10_eq primes23_11_eq

private def primes23_9 : List ℕ := segment23_9 ++ primes23_10

private theorem primes23_9_eq : primesIn 62131 63299 = primes23_9 := by
  unfold primes23_9
  exact primesIn_join_checked (a := 62131) (b := 62331) (c := 63299)
    (xs := segment23_9) (ys := primes23_10) (by decide) (by decide)
    segment23_9_eq primes23_10_eq

private def primes23_8 : List ℕ := segment23_8 ++ primes23_9

private theorem primes23_8_eq : primesIn 61931 63299 = primes23_8 := by
  unfold primes23_8
  exact primesIn_join_checked (a := 61931) (b := 62131) (c := 63299)
    (xs := segment23_8) (ys := primes23_9) (by decide) (by decide)
    segment23_8_eq primes23_9_eq

private def primes23_7 : List ℕ := segment23_7 ++ primes23_8

private theorem primes23_7_eq : primesIn 61731 63299 = primes23_7 := by
  unfold primes23_7
  exact primesIn_join_checked (a := 61731) (b := 61931) (c := 63299)
    (xs := segment23_7) (ys := primes23_8) (by decide) (by decide)
    segment23_7_eq primes23_8_eq

private def primes23_6 : List ℕ := segment23_6 ++ primes23_7

private theorem primes23_6_eq : primesIn 61531 63299 = primes23_6 := by
  unfold primes23_6
  exact primesIn_join_checked (a := 61531) (b := 61731) (c := 63299)
    (xs := segment23_6) (ys := primes23_7) (by decide) (by decide)
    segment23_6_eq primes23_7_eq

private def primes23_5 : List ℕ := segment23_5 ++ primes23_6

private theorem primes23_5_eq : primesIn 61331 63299 = primes23_5 := by
  unfold primes23_5
  exact primesIn_join_checked (a := 61331) (b := 61531) (c := 63299)
    (xs := segment23_5) (ys := primes23_6) (by decide) (by decide)
    segment23_5_eq primes23_6_eq

private def primes23_4 : List ℕ := segment23_4 ++ primes23_5

private theorem primes23_4_eq : primesIn 61131 63299 = primes23_4 := by
  unfold primes23_4
  exact primesIn_join_checked (a := 61131) (b := 61331) (c := 63299)
    (xs := segment23_4) (ys := primes23_5) (by decide) (by decide)
    segment23_4_eq primes23_5_eq

private def primes23_3 : List ℕ := segment23_3 ++ primes23_4

private theorem primes23_3_eq : primesIn 60931 63299 = primes23_3 := by
  unfold primes23_3
  exact primesIn_join_checked (a := 60931) (b := 61131) (c := 63299)
    (xs := segment23_3) (ys := primes23_4) (by decide) (by decide)
    segment23_3_eq primes23_4_eq

private def primes23_2 : List ℕ := segment23_2 ++ primes23_3

private theorem primes23_2_eq : primesIn 60731 63299 = primes23_2 := by
  unfold primes23_2
  exact primesIn_join_checked (a := 60731) (b := 60931) (c := 63299)
    (xs := segment23_2) (ys := primes23_3) (by decide) (by decide)
    segment23_2_eq primes23_3_eq

private def primes23_1 : List ℕ := segment23_1 ++ primes23_2

private theorem primes23_1_eq : primesIn 60531 63299 = primes23_1 := by
  unfold primes23_1
  exact primesIn_join_checked (a := 60531) (b := 60731) (c := 63299)
    (xs := segment23_1) (ys := primes23_2) (by decide) (by decide)
    segment23_1_eq primes23_2_eq

private def primes23_0 : List ℕ := segment23_0 ++ primes23_1

private theorem primes23_0_eq : primesIn 60331 63299 = primes23_0 := by
  unfold primes23_0
  exact primesIn_join_checked (a := 60331) (b := 60531) (c := 63299)
    (xs := segment23_0) (ys := primes23_1) (by decide) (by decide)
    segment23_0_eq primes23_1_eq

private def lengths23 : List ℕ := [4, 2, 1, 1, 1, 3, 2, 1, 2, 1, 1, 11, 2, 1, 4, 5, 1, 2, 2, 4, 4, 4, 2, 2, 3, 2, 2, 3, 1, 1, 2, 2, 3, 4, 2, 2, 3, 1, 3, 3, 3, 5, 1, 3, 10, 1, 3, 2, 1, 2, 2, 3, 1, 2, 1, 2, 4, 3, 4, 2, 1, 6, 1, 6, 1, 1, 4, 2, 2, 1, 1, 2, 5, 3, 3, 1, 4, 4, 2, 2, 1, 2, 3, 1, 2, 2, 4, 2, 4, 6, 2, 4, 3, 2, 1, 1, 2, 1, 2, 2]

theorem clusterBlock23 :
    VerifiedClusterBlock ⟨2100, 60331, some 60317⟩ ⟨2200, 63299, some 63281⟩ := by
  refine ⟨primes23_0, lengths23, primes23_0_eq, ?_, by decide +kernel⟩
  exact (encodedLengths_eq 2100 100 (by decide) (by decide +kernel)).trans (by decide +kernel)

private def segment24_0 : List ℕ := [63299, 63311, 63313, 63317, 63331, 63337, 63347, 63353, 63361, 63367, 63377, 63389, 63391, 63397, 63409, 63419, 63421, 63439, 63443, 63463, 63467, 63473, 63487, 63493]

private theorem segment24_0_eq : primesIn 63299 63499 = segment24_0 := by decide +kernel

private def segment24_1 : List ℕ := [63499, 63521, 63527, 63533, 63541, 63559, 63577, 63587, 63589, 63599, 63601, 63607, 63611, 63617, 63629, 63647, 63649, 63659, 63667, 63671, 63689, 63691, 63697]

private theorem segment24_1_eq : primesIn 63499 63699 = segment24_1 := by decide +kernel

private def segment24_2 : List ℕ := [63703, 63709, 63719, 63727, 63737, 63743, 63761, 63773, 63781, 63793, 63799, 63803, 63809, 63823, 63839, 63841, 63853, 63857, 63863]

private theorem segment24_2_eq : primesIn 63699 63899 = segment24_2 := by decide +kernel

private def segment24_3 : List ℕ := [63901, 63907, 63913, 63929, 63949, 63977, 63997, 64007, 64013, 64019, 64033, 64037, 64063, 64067, 64081, 64091]

private theorem segment24_3_eq : primesIn 63899 64099 = segment24_3 := by decide +kernel

private def segment24_4 : List ℕ := [64109, 64123, 64151, 64153, 64157, 64171, 64187, 64189, 64217, 64223, 64231, 64237, 64271, 64279, 64283]

private theorem segment24_4_eq : primesIn 64099 64299 = segment24_4 := by decide +kernel

private def segment24_5 : List ℕ := [64301, 64303, 64319, 64327, 64333, 64373, 64381, 64399, 64403, 64433, 64439, 64451, 64453, 64483, 64489]

private theorem segment24_5_eq : primesIn 64299 64499 = segment24_5 := by decide +kernel

private def segment24_6 : List ℕ := [64499, 64513, 64553, 64567, 64577, 64579, 64591, 64601, 64609, 64613, 64621, 64627, 64633, 64661, 64663, 64667, 64679, 64693]

private theorem segment24_6_eq : primesIn 64499 64699 = segment24_6 := by decide +kernel

private def segment24_7 : List ℕ := [64709, 64717, 64747, 64763, 64781, 64783, 64793, 64811, 64817, 64849, 64853, 64871, 64877, 64879, 64891]

private theorem segment24_7_eq : primesIn 64699 64899 = segment24_7 := by decide +kernel

private def segment24_8 : List ℕ := [64901, 64919, 64921, 64927, 64937, 64951, 64969, 64997, 65003, 65011, 65027, 65029, 65033, 65053, 65063, 65071, 65089]

private theorem segment24_8_eq : primesIn 64899 65099 = segment24_8 := by decide +kernel

private def segment24_9 : List ℕ := [65099, 65101, 65111, 65119, 65123, 65129, 65141, 65147, 65167, 65171, 65173, 65179, 65183, 65203, 65213, 65239, 65257, 65267, 65269, 65287, 65293]

private theorem segment24_9_eq : primesIn 65099 65299 = segment24_9 := by decide +kernel

private def segment24_10 : List ℕ := [65309, 65323, 65327, 65353, 65357, 65371, 65381, 65393, 65407, 65413, 65419, 65423, 65437, 65447, 65449, 65479, 65497]

private theorem segment24_10_eq : primesIn 65299 65499 = segment24_10 := by decide +kernel

private def segment24_11 : List ℕ := [65519, 65521, 65537, 65539, 65543, 65551, 65557, 65563, 65579, 65581, 65587, 65599, 65609, 65617, 65629, 65633, 65647, 65651, 65657, 65677, 65687]

private theorem segment24_11_eq : primesIn 65499 65699 = segment24_11 := by decide +kernel

private def segment24_12 : List ℕ := [65699, 65701, 65707, 65713, 65717, 65719, 65729, 65731, 65761, 65777, 65789, 65809, 65827, 65831, 65837, 65839, 65843, 65851, 65867, 65881]

private theorem segment24_12_eq : primesIn 65699 65899 = segment24_12 := by decide +kernel

private def segment24_13 : List ℕ := [65899, 65921, 65927, 65929, 65951, 65957, 65963, 65981, 65983, 65993, 66029, 66037, 66041, 66047, 66067, 66071]

private theorem segment24_13_eq : primesIn 65899 66083 = segment24_13 := by decide +kernel

private def primes24_13 : List ℕ := segment24_13

private theorem primes24_13_eq : primesIn 65899 66083 = primes24_13 :=
  segment24_13_eq

private def primes24_12 : List ℕ := segment24_12 ++ primes24_13

private theorem primes24_12_eq : primesIn 65699 66083 = primes24_12 := by
  unfold primes24_12
  exact primesIn_join_checked (a := 65699) (b := 65899) (c := 66083)
    (xs := segment24_12) (ys := primes24_13) (by decide) (by decide)
    segment24_12_eq primes24_13_eq

private def primes24_11 : List ℕ := segment24_11 ++ primes24_12

private theorem primes24_11_eq : primesIn 65499 66083 = primes24_11 := by
  unfold primes24_11
  exact primesIn_join_checked (a := 65499) (b := 65699) (c := 66083)
    (xs := segment24_11) (ys := primes24_12) (by decide) (by decide)
    segment24_11_eq primes24_12_eq

private def primes24_10 : List ℕ := segment24_10 ++ primes24_11

private theorem primes24_10_eq : primesIn 65299 66083 = primes24_10 := by
  unfold primes24_10
  exact primesIn_join_checked (a := 65299) (b := 65499) (c := 66083)
    (xs := segment24_10) (ys := primes24_11) (by decide) (by decide)
    segment24_10_eq primes24_11_eq

private def primes24_9 : List ℕ := segment24_9 ++ primes24_10

private theorem primes24_9_eq : primesIn 65099 66083 = primes24_9 := by
  unfold primes24_9
  exact primesIn_join_checked (a := 65099) (b := 65299) (c := 66083)
    (xs := segment24_9) (ys := primes24_10) (by decide) (by decide)
    segment24_9_eq primes24_10_eq

private def primes24_8 : List ℕ := segment24_8 ++ primes24_9

private theorem primes24_8_eq : primesIn 64899 66083 = primes24_8 := by
  unfold primes24_8
  exact primesIn_join_checked (a := 64899) (b := 65099) (c := 66083)
    (xs := segment24_8) (ys := primes24_9) (by decide) (by decide)
    segment24_8_eq primes24_9_eq

private def primes24_7 : List ℕ := segment24_7 ++ primes24_8

private theorem primes24_7_eq : primesIn 64699 66083 = primes24_7 := by
  unfold primes24_7
  exact primesIn_join_checked (a := 64699) (b := 64899) (c := 66083)
    (xs := segment24_7) (ys := primes24_8) (by decide) (by decide)
    segment24_7_eq primes24_8_eq

private def primes24_6 : List ℕ := segment24_6 ++ primes24_7

private theorem primes24_6_eq : primesIn 64499 66083 = primes24_6 := by
  unfold primes24_6
  exact primesIn_join_checked (a := 64499) (b := 64699) (c := 66083)
    (xs := segment24_6) (ys := primes24_7) (by decide) (by decide)
    segment24_6_eq primes24_7_eq

private def primes24_5 : List ℕ := segment24_5 ++ primes24_6

private theorem primes24_5_eq : primesIn 64299 66083 = primes24_5 := by
  unfold primes24_5
  exact primesIn_join_checked (a := 64299) (b := 64499) (c := 66083)
    (xs := segment24_5) (ys := primes24_6) (by decide) (by decide)
    segment24_5_eq primes24_6_eq

private def primes24_4 : List ℕ := segment24_4 ++ primes24_5

private theorem primes24_4_eq : primesIn 64099 66083 = primes24_4 := by
  unfold primes24_4
  exact primesIn_join_checked (a := 64099) (b := 64299) (c := 66083)
    (xs := segment24_4) (ys := primes24_5) (by decide) (by decide)
    segment24_4_eq primes24_5_eq

private def primes24_3 : List ℕ := segment24_3 ++ primes24_4

private theorem primes24_3_eq : primesIn 63899 66083 = primes24_3 := by
  unfold primes24_3
  exact primesIn_join_checked (a := 63899) (b := 64099) (c := 66083)
    (xs := segment24_3) (ys := primes24_4) (by decide) (by decide)
    segment24_3_eq primes24_4_eq

private def primes24_2 : List ℕ := segment24_2 ++ primes24_3

private theorem primes24_2_eq : primesIn 63699 66083 = primes24_2 := by
  unfold primes24_2
  exact primesIn_join_checked (a := 63699) (b := 63899) (c := 66083)
    (xs := segment24_2) (ys := primes24_3) (by decide) (by decide)
    segment24_2_eq primes24_3_eq

private def primes24_1 : List ℕ := segment24_1 ++ primes24_2

private theorem primes24_1_eq : primesIn 63499 66083 = primes24_1 := by
  unfold primes24_1
  exact primesIn_join_checked (a := 63499) (b := 63699) (c := 66083)
    (xs := segment24_1) (ys := primes24_2) (by decide) (by decide)
    segment24_1_eq primes24_2_eq

private def primes24_0 : List ℕ := segment24_0 ++ primes24_1

private theorem primes24_0_eq : primesIn 63299 66083 = primes24_0 := by
  unfold primes24_0
  exact primesIn_join_checked (a := 63299) (b := 63499) (c := 66083)
    (xs := segment24_0) (ys := primes24_1) (by decide) (by decide)
    segment24_0_eq primes24_1_eq

private def lengths24 : List ℕ := [1, 3, 7, 3, 3, 2, 3, 3, 4, 1, 8, 1, 5, 9, 1, 2, 4, 1, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 1, 1, 3, 1, 2, 4, 3, 2, 3, 2, 2, 2, 2, 3, 1, 1, 3, 7, 3, 1, 1, 2, 1, 1, 3, 2, 2, 3, 2, 4, 1, 1, 3, 3, 3, 7, 2, 5, 2, 1, 3, 2, 1, 2, 2, 2, 1, 4, 3, 1, 1, 2, 6, 3, 3, 2, 3, 2, 8, 1, 1, 1, 1, 6, 1, 1, 1, 3, 3, 3, 4, 2]

theorem clusterBlock24 :
    VerifiedClusterBlock ⟨2200, 63299, some 63281⟩ ⟨2300, 66083, some 66071⟩ := by
  refine ⟨primes24_0, lengths24, primes24_0_eq, ?_, by decide +kernel⟩
  exact (encodedLengths_eq 2200 100 (by decide) (by decide +kernel)).trans (by decide +kernel)
