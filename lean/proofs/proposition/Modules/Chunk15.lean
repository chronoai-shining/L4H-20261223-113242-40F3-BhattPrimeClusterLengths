import Blocks

private def segment75_0 : List ℕ := [204509, 204511, 204517, 204521, 204557, 204563, 204583, 204587, 204599, 204601, 204613, 204623, 204641, 204667, 204679, 204707]

private theorem segment75_0_eq : primesIn 204509 204709 = segment75_0 := by decide +kernel

private def segment75_1 : List ℕ := [204719, 204733, 204749, 204751, 204781, 204791, 204793, 204797, 204803, 204821, 204857, 204859, 204871, 204887]

private theorem segment75_1_eq : primesIn 204709 204909 = segment75_1 := by decide +kernel

private def segment75_2 : List ℕ := [204913, 204917, 204923, 204931, 204947, 204973, 204979, 204983, 205019, 205031, 205033, 205043, 205063, 205069, 205081, 205097, 205103]

private theorem segment75_2_eq : primesIn 204909 205109 = segment75_2 := by decide +kernel

private def segment75_3 : List ℕ := [205111, 205129, 205133, 205141, 205151, 205157, 205171, 205187, 205201, 205211, 205213, 205223, 205237, 205253, 205267, 205297, 205307]

private theorem segment75_3_eq : primesIn 205109 205309 = segment75_3 := by decide +kernel

private def segment75_4 : List ℕ := [205319, 205327, 205339, 205357, 205391, 205397, 205399, 205417, 205421, 205423, 205427, 205433, 205441, 205453, 205463, 205477, 205483, 205487, 205493, 205507]

private theorem segment75_4_eq : primesIn 205309 205509 = segment75_4 := by decide +kernel

private def segment75_5 : List ℕ := [205519, 205529, 205537, 205549, 205553, 205559, 205589, 205603, 205607, 205619, 205627, 205633, 205651, 205657, 205661, 205663, 205703]

private theorem segment75_5_eq : primesIn 205509 205709 = segment75_5 := by decide +kernel

private def segment75_6 : List ℕ := [205721, 205759, 205763, 205783, 205817, 205823, 205837, 205847, 205879, 205883]

private theorem segment75_6_eq : primesIn 205709 205909 = segment75_6 := by decide +kernel

private def segment75_7 : List ℕ := [205913, 205937, 205949, 205951, 205957, 205963, 205967, 205981, 205991, 205993, 206009, 206021, 206027, 206033, 206039, 206047, 206051, 206069, 206077, 206081, 206083]

private theorem segment75_7_eq : primesIn 205909 206109 = segment75_7 := by decide +kernel

private def segment75_8 : List ℕ := [206123, 206153, 206177, 206179, 206183, 206191, 206197, 206203, 206209, 206221, 206233, 206237, 206249, 206251, 206263, 206273, 206279, 206281, 206291, 206299, 206303]

private theorem segment75_8_eq : primesIn 206109 206309 = segment75_8 := by decide +kernel

private def segment75_9 : List ℕ := [206341, 206347, 206351, 206369, 206383, 206399, 206407, 206411, 206413, 206419, 206447, 206461, 206467, 206477, 206483, 206489, 206501]

private theorem segment75_9_eq : primesIn 206309 206509 = segment75_9 := by decide +kernel

private def segment75_10 : List ℕ := [206519, 206527, 206543, 206551, 206593, 206597, 206603, 206623, 206627, 206639, 206641, 206651, 206699]

private theorem segment75_10_eq : primesIn 206509 206709 = segment75_10 := by decide +kernel

private def segment75_11 : List ℕ := [206749, 206779, 206783, 206803, 206807, 206813, 206819, 206821, 206827, 206879, 206887, 206897]

private theorem segment75_11_eq : primesIn 206709 206909 = segment75_11 := by decide +kernel

private def segment75_12 : List ℕ := [206909, 206911, 206917, 206923, 206933, 206939, 206951, 206953, 206993, 207013, 207017, 207029, 207037, 207041, 207061, 207073, 207079]

private theorem segment75_12_eq : primesIn 206909 207109 = segment75_12 := by decide +kernel

private def segment75_13 : List ℕ := [207113, 207121, 207127, 207139, 207169, 207187, 207191, 207197, 207199, 207227, 207239, 207241, 207257, 207269]

private theorem segment75_13_eq : primesIn 207109 207287 = segment75_13 := by decide +kernel

private def primes75_13 : List ℕ := segment75_13

private theorem primes75_13_eq : primesIn 207109 207287 = primes75_13 :=
  segment75_13_eq

private def primes75_12 : List ℕ := segment75_12 ++ primes75_13

private theorem primes75_12_eq : primesIn 206909 207287 = primes75_12 := by
  unfold primes75_12
  exact primesIn_join_checked (a := 206909) (b := 207109) (c := 207287)
    (xs := segment75_12) (ys := primes75_13) (by decide) (by decide)
    segment75_12_eq primes75_13_eq

private def primes75_11 : List ℕ := segment75_11 ++ primes75_12

private theorem primes75_11_eq : primesIn 206709 207287 = primes75_11 := by
  unfold primes75_11
  exact primesIn_join_checked (a := 206709) (b := 206909) (c := 207287)
    (xs := segment75_11) (ys := primes75_12) (by decide) (by decide)
    segment75_11_eq primes75_12_eq

private def primes75_10 : List ℕ := segment75_10 ++ primes75_11

private theorem primes75_10_eq : primesIn 206509 207287 = primes75_10 := by
  unfold primes75_10
  exact primesIn_join_checked (a := 206509) (b := 206709) (c := 207287)
    (xs := segment75_10) (ys := primes75_11) (by decide) (by decide)
    segment75_10_eq primes75_11_eq

private def primes75_9 : List ℕ := segment75_9 ++ primes75_10

private theorem primes75_9_eq : primesIn 206309 207287 = primes75_9 := by
  unfold primes75_9
  exact primesIn_join_checked (a := 206309) (b := 206509) (c := 207287)
    (xs := segment75_9) (ys := primes75_10) (by decide) (by decide)
    segment75_9_eq primes75_10_eq

private def primes75_8 : List ℕ := segment75_8 ++ primes75_9

private theorem primes75_8_eq : primesIn 206109 207287 = primes75_8 := by
  unfold primes75_8
  exact primesIn_join_checked (a := 206109) (b := 206309) (c := 207287)
    (xs := segment75_8) (ys := primes75_9) (by decide) (by decide)
    segment75_8_eq primes75_9_eq

private def primes75_7 : List ℕ := segment75_7 ++ primes75_8

private theorem primes75_7_eq : primesIn 205909 207287 = primes75_7 := by
  unfold primes75_7
  exact primesIn_join_checked (a := 205909) (b := 206109) (c := 207287)
    (xs := segment75_7) (ys := primes75_8) (by decide) (by decide)
    segment75_7_eq primes75_8_eq

private def primes75_6 : List ℕ := segment75_6 ++ primes75_7

private theorem primes75_6_eq : primesIn 205709 207287 = primes75_6 := by
  unfold primes75_6
  exact primesIn_join_checked (a := 205709) (b := 205909) (c := 207287)
    (xs := segment75_6) (ys := primes75_7) (by decide) (by decide)
    segment75_6_eq primes75_7_eq

private def primes75_5 : List ℕ := segment75_5 ++ primes75_6

private theorem primes75_5_eq : primesIn 205509 207287 = primes75_5 := by
  unfold primes75_5
  exact primesIn_join_checked (a := 205509) (b := 205709) (c := 207287)
    (xs := segment75_5) (ys := primes75_6) (by decide) (by decide)
    segment75_5_eq primes75_6_eq

private def primes75_4 : List ℕ := segment75_4 ++ primes75_5

private theorem primes75_4_eq : primesIn 205309 207287 = primes75_4 := by
  unfold primes75_4
  exact primesIn_join_checked (a := 205309) (b := 205509) (c := 207287)
    (xs := segment75_4) (ys := primes75_5) (by decide) (by decide)
    segment75_4_eq primes75_5_eq

private def primes75_3 : List ℕ := segment75_3 ++ primes75_4

private theorem primes75_3_eq : primesIn 205109 207287 = primes75_3 := by
  unfold primes75_3
  exact primesIn_join_checked (a := 205109) (b := 205309) (c := 207287)
    (xs := segment75_3) (ys := primes75_4) (by decide) (by decide)
    segment75_3_eq primes75_4_eq

private def primes75_2 : List ℕ := segment75_2 ++ primes75_3

private theorem primes75_2_eq : primesIn 204909 207287 = primes75_2 := by
  unfold primes75_2
  exact primesIn_join_checked (a := 204909) (b := 205109) (c := 207287)
    (xs := segment75_2) (ys := primes75_3) (by decide) (by decide)
    segment75_2_eq primes75_3_eq

private def primes75_1 : List ℕ := segment75_1 ++ primes75_2

private theorem primes75_1_eq : primesIn 204709 207287 = primes75_1 := by
  unfold primes75_1
  exact primesIn_join_checked (a := 204709) (b := 204909) (c := 207287)
    (xs := segment75_1) (ys := primes75_2) (by decide) (by decide)
    segment75_1_eq primes75_2_eq

private def primes75_0 : List ℕ := segment75_0 ++ primes75_1

private theorem primes75_0_eq : primesIn 204509 207287 = primes75_0 := by
  unfold primes75_0
  exact primesIn_join_checked (a := 204509) (b := 204709) (c := 207287)
    (xs := segment75_0) (ys := primes75_1) (by decide) (by decide)
    segment75_0_eq primes75_1_eq

private def lengths75 : List ℕ := [4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 2, 5, 1, 2, 1, 1, 4, 1, 3, 1, 3, 2, 1, 3, 5, 1, 1, 4, 1, 1, 1, 2, 2, 1, 1, 3, 6, 2, 4, 1, 3, 3, 1, 2, 3, 4, 1, 1, 2, 1, 2, 2, 2, 1, 1, 5, 3, 1, 6, 4, 1, 1, 7, 1, 2, 2, 7, 3, 1, 1, 5, 1, 5, 1, 2, 2, 3, 2, 3, 1, 1, 2, 6, 3, 6, 2, 1, 2, 3, 1, 2, 3, 1, 1, 4, 1, 2, 1, 1]

theorem clusterBlock75 :
    VerifiedClusterBlock ⟨7300, 204509, some 204487⟩ ⟨7400, 207287, some 207269⟩ := by
  refine ⟨primes75_0, lengths75, primes75_0_eq, ?_, by decide +kernel⟩
  exact (encodedLengths_eq 7300 100 (by decide) (by decide +kernel)).trans (by decide +kernel)

private def segment76_0 : List ℕ := [207287, 207293, 207301, 207307, 207329, 207331, 207341, 207343, 207367, 207371, 207377, 207401, 207409, 207433, 207443, 207457, 207463, 207469, 207479, 207481]

private theorem segment76_0_eq : primesIn 207287 207487 = segment76_0 := by decide +kernel

private def segment76_1 : List ℕ := [207491, 207497, 207509, 207511, 207517, 207521, 207523, 207541, 207547, 207551, 207563, 207569, 207589, 207593, 207619, 207629, 207643, 207653, 207661, 207671, 207673, 207679]

private theorem segment76_1_eq : primesIn 207487 207687 = segment76_1 := by decide +kernel

private def segment76_2 : List ℕ := [207709, 207719, 207721, 207743, 207763, 207769, 207797, 207799, 207811, 207821, 207833, 207847, 207869, 207877]

private theorem segment76_2_eq : primesIn 207687 207887 = segment76_2 := by decide +kernel

private def segment76_3 : List ℕ := [207923, 207931, 207941, 207947, 207953, 207967, 207971, 207973, 207997, 208001, 208003, 208009, 208037, 208049, 208057, 208067, 208073]

private theorem segment76_3_eq : primesIn 207887 208087 = segment76_3 := by decide +kernel

private def segment76_4 : List ℕ := [208099, 208111, 208121, 208129, 208139, 208141, 208147, 208189, 208207, 208213, 208217, 208223, 208231, 208253, 208261, 208277, 208279, 208283]

private theorem segment76_4_eq : primesIn 208087 208287 = segment76_4 := by decide +kernel

private def segment76_5 : List ℕ := [208291, 208309, 208319, 208333, 208337, 208367, 208379, 208387, 208391, 208393, 208409, 208433, 208441, 208457, 208459, 208463, 208469]

private theorem segment76_5_eq : primesIn 208287 208487 = segment76_5 := by decide +kernel

private def segment76_6 : List ℕ := [208489, 208493, 208499, 208501, 208511, 208513, 208519, 208529, 208553, 208577, 208589, 208591, 208609, 208627, 208631, 208657, 208667, 208673]

private theorem segment76_6_eq : primesIn 208487 208687 = segment76_6 := by decide +kernel

private def segment76_7 : List ℕ := [208687, 208697, 208699, 208721, 208729, 208739, 208759, 208787, 208799, 208807, 208837, 208843, 208877]

private theorem segment76_7_eq : primesIn 208687 208887 = segment76_7 := by decide +kernel

private def segment76_8 : List ℕ := [208889, 208891, 208907, 208927, 208931, 208933, 208961, 208963, 208991, 208993, 208997, 209021, 209029, 209039, 209063, 209071]

private theorem segment76_8_eq : primesIn 208887 209087 = segment76_8 := by decide +kernel

private def segment76_9 : List ℕ := [209089, 209123, 209147, 209159, 209173, 209179, 209189, 209201, 209203, 209213, 209221, 209227, 209233, 209249, 209257, 209263, 209267, 209269]

private theorem segment76_9_eq : primesIn 209087 209287 = segment76_9 := by decide +kernel

private def segment76_10 : List ℕ := [209299, 209311, 209317, 209327, 209333, 209347, 209353, 209357, 209359, 209371, 209381, 209393, 209401, 209431, 209441, 209449, 209459, 209471, 209477]

private theorem segment76_10_eq : primesIn 209287 209487 = segment76_10 := by decide +kernel

private def segment76_11 : List ℕ := [209497, 209519, 209533, 209543, 209549, 209563, 209567, 209569, 209579, 209581, 209597, 209621, 209623, 209639, 209647, 209659, 209669]

private theorem segment76_11_eq : primesIn 209487 209687 = segment76_11 := by decide +kernel

private def segment76_12 : List ℕ := [209687, 209701, 209707, 209717, 209719, 209743, 209767, 209771, 209789, 209801, 209809, 209813, 209819, 209821, 209837, 209851, 209857, 209861]

private theorem segment76_12_eq : primesIn 209687 209887 = segment76_12 := by decide +kernel

private def segment76_13 : List ℕ := [209887, 209917, 209927, 209929, 209939, 209953, 209959, 209971, 209977, 209983, 209987, 210011, 210019, 210031, 210037, 210053, 210071]

private theorem segment76_13_eq : primesIn 209887 210087 = segment76_13 := by decide +kernel

private def segment76_14 : List ℕ := [210097, 210101, 210109, 210113, 210127, 210131, 210139, 210143, 210157]

private theorem segment76_14_eq : primesIn 210087 210169 = segment76_14 := by decide +kernel

private def primes76_14 : List ℕ := segment76_14

private theorem primes76_14_eq : primesIn 210087 210169 = primes76_14 :=
  segment76_14_eq

private def primes76_13 : List ℕ := segment76_13 ++ primes76_14

private theorem primes76_13_eq : primesIn 209887 210169 = primes76_13 := by
  unfold primes76_13
  exact primesIn_join_checked (a := 209887) (b := 210087) (c := 210169)
    (xs := segment76_13) (ys := primes76_14) (by decide) (by decide)
    segment76_13_eq primes76_14_eq

private def primes76_12 : List ℕ := segment76_12 ++ primes76_13

private theorem primes76_12_eq : primesIn 209687 210169 = primes76_12 := by
  unfold primes76_12
  exact primesIn_join_checked (a := 209687) (b := 209887) (c := 210169)
    (xs := segment76_12) (ys := primes76_13) (by decide) (by decide)
    segment76_12_eq primes76_13_eq

private def primes76_11 : List ℕ := segment76_11 ++ primes76_12

private theorem primes76_11_eq : primesIn 209487 210169 = primes76_11 := by
  unfold primes76_11
  exact primesIn_join_checked (a := 209487) (b := 209687) (c := 210169)
    (xs := segment76_11) (ys := primes76_12) (by decide) (by decide)
    segment76_11_eq primes76_12_eq

private def primes76_10 : List ℕ := segment76_10 ++ primes76_11

private theorem primes76_10_eq : primesIn 209287 210169 = primes76_10 := by
  unfold primes76_10
  exact primesIn_join_checked (a := 209287) (b := 209487) (c := 210169)
    (xs := segment76_10) (ys := primes76_11) (by decide) (by decide)
    segment76_10_eq primes76_11_eq

private def primes76_9 : List ℕ := segment76_9 ++ primes76_10

private theorem primes76_9_eq : primesIn 209087 210169 = primes76_9 := by
  unfold primes76_9
  exact primesIn_join_checked (a := 209087) (b := 209287) (c := 210169)
    (xs := segment76_9) (ys := primes76_10) (by decide) (by decide)
    segment76_9_eq primes76_10_eq

private def primes76_8 : List ℕ := segment76_8 ++ primes76_9

private theorem primes76_8_eq : primesIn 208887 210169 = primes76_8 := by
  unfold primes76_8
  exact primesIn_join_checked (a := 208887) (b := 209087) (c := 210169)
    (xs := segment76_8) (ys := primes76_9) (by decide) (by decide)
    segment76_8_eq primes76_9_eq

private def primes76_7 : List ℕ := segment76_7 ++ primes76_8

private theorem primes76_7_eq : primesIn 208687 210169 = primes76_7 := by
  unfold primes76_7
  exact primesIn_join_checked (a := 208687) (b := 208887) (c := 210169)
    (xs := segment76_7) (ys := primes76_8) (by decide) (by decide)
    segment76_7_eq primes76_8_eq

private def primes76_6 : List ℕ := segment76_6 ++ primes76_7

private theorem primes76_6_eq : primesIn 208487 210169 = primes76_6 := by
  unfold primes76_6
  exact primesIn_join_checked (a := 208487) (b := 208687) (c := 210169)
    (xs := segment76_6) (ys := primes76_7) (by decide) (by decide)
    segment76_6_eq primes76_7_eq

private def primes76_5 : List ℕ := segment76_5 ++ primes76_6

private theorem primes76_5_eq : primesIn 208287 210169 = primes76_5 := by
  unfold primes76_5
  exact primesIn_join_checked (a := 208287) (b := 208487) (c := 210169)
    (xs := segment76_5) (ys := primes76_6) (by decide) (by decide)
    segment76_5_eq primes76_6_eq

private def primes76_4 : List ℕ := segment76_4 ++ primes76_5

private theorem primes76_4_eq : primesIn 208087 210169 = primes76_4 := by
  unfold primes76_4
  exact primesIn_join_checked (a := 208087) (b := 208287) (c := 210169)
    (xs := segment76_4) (ys := primes76_5) (by decide) (by decide)
    segment76_4_eq primes76_5_eq

private def primes76_3 : List ℕ := segment76_3 ++ primes76_4

private theorem primes76_3_eq : primesIn 207887 210169 = primes76_3 := by
  unfold primes76_3
  exact primesIn_join_checked (a := 207887) (b := 208087) (c := 210169)
    (xs := segment76_3) (ys := primes76_4) (by decide) (by decide)
    segment76_3_eq primes76_4_eq

private def primes76_2 : List ℕ := segment76_2 ++ primes76_3

private theorem primes76_2_eq : primesIn 207687 210169 = primes76_2 := by
  unfold primes76_2
  exact primesIn_join_checked (a := 207687) (b := 207887) (c := 210169)
    (xs := segment76_2) (ys := primes76_3) (by decide) (by decide)
    segment76_2_eq primes76_3_eq

private def primes76_1 : List ℕ := segment76_1 ++ primes76_2

private theorem primes76_1_eq : primesIn 207487 210169 = primes76_1 := by
  unfold primes76_1
  exact primesIn_join_checked (a := 207487) (b := 207687) (c := 210169)
    (xs := segment76_1) (ys := primes76_2) (by decide) (by decide)
    segment76_1_eq primes76_2_eq

private def primes76_0 : List ℕ := segment76_0 ++ primes76_1

private theorem primes76_0_eq : primesIn 207287 210169 = primes76_0 := by
  unfold primes76_0
  exact primesIn_join_checked (a := 207287) (b := 207487) (c := 210169)
    (xs := segment76_0) (ys := primes76_1) (by decide) (by decide)
    segment76_0_eq primes76_1_eq

private def lengths76 : List ℕ := [4, 4, 3, 2, 2, 7, 5, 3, 2, 2, 2, 6, 3, 1, 2, 2, 2, 1, 1, 2, 5, 3, 4, 1, 4, 1, 6, 1, 5, 2, 4, 2, 2, 1, 4, 1, 2, 4, 8, 1, 1, 2, 1, 2, 3, 3, 3, 1, 1, 2, 2, 1, 2, 1, 3, 2, 3, 3, 2, 1, 1, 1, 1, 3, 6, 5, 1, 4, 4, 2, 2, 4, 2, 1, 1, 3, 5, 1, 2, 2, 2, 1, 4, 1, 2, 1, 5, 1, 3, 1, 4, 2, 4, 2, 2, 1, 1, 4, 4, 1]

theorem clusterBlock76 :
    VerifiedClusterBlock ⟨7400, 207287, some 207269⟩ ⟨7500, 210169, some 210157⟩ := by
  refine ⟨primes76_0, lengths76, primes76_0_eq, ?_, by decide +kernel⟩
  exact (encodedLengths_eq 7400 100 (by decide) (by decide +kernel)).trans (by decide +kernel)

private def segment77_0 : List ℕ := [210169, 210173, 210187, 210191, 210193, 210209, 210229, 210233, 210241, 210247, 210257, 210263, 210277, 210283, 210299, 210317, 210319, 210323, 210347, 210359, 210361]

private theorem segment77_0_eq : primesIn 210169 210369 = segment77_0 := by decide +kernel

private def segment77_1 : List ℕ := [210391, 210401, 210403, 210407, 210421, 210437, 210461, 210467, 210481, 210487, 210491, 210499, 210523, 210527, 210533, 210557]

private theorem segment77_1_eq : primesIn 210369 210569 = segment77_1 := by decide +kernel

private def segment77_2 : List ℕ := [210599, 210601, 210619, 210631, 210643, 210659, 210671, 210709, 210713, 210719, 210731, 210739, 210761]

private theorem segment77_2_eq : primesIn 210569 210769 = segment77_2 := by decide +kernel

private def segment77_3 : List ℕ := [210773, 210803, 210809, 210811, 210823, 210827, 210839, 210853, 210857, 210869, 210901, 210907, 210911, 210913, 210923, 210929, 210943, 210961, 210967]

private theorem segment77_3_eq : primesIn 210769 210969 = segment77_3 := by decide +kernel

private def segment77_4 : List ℕ := [211007, 211039, 211049, 211051, 211061, 211063, 211067, 211073, 211093, 211097, 211129, 211151, 211153]

private theorem segment77_4_eq : primesIn 210969 211169 = segment77_4 := by decide +kernel

private def segment77_5 : List ℕ := [211177, 211187, 211193, 211199, 211213, 211217, 211219, 211229, 211231, 211241, 211247, 211271, 211283, 211291, 211297, 211313, 211319, 211333, 211339, 211349]

private theorem segment77_5_eq : primesIn 211169 211369 = segment77_5 := by decide +kernel

private def segment77_6 : List ℕ := [211369, 211373, 211403, 211427, 211433, 211441, 211457, 211469, 211493, 211499, 211501, 211507, 211543, 211559]

private theorem segment77_6_eq : primesIn 211369 211569 = segment77_6 := by decide +kernel

private def segment77_7 : List ℕ := [211571, 211573, 211583, 211597, 211619, 211639, 211643, 211657, 211661, 211663, 211681, 211691, 211693, 211711, 211723, 211727, 211741, 211747]

private theorem segment77_7_eq : primesIn 211569 211769 = segment77_7 := by decide +kernel

private def segment77_8 : List ℕ := [211777, 211781, 211789, 211801, 211811, 211817, 211859, 211867, 211873, 211877, 211879, 211889, 211891, 211927, 211931, 211933, 211943, 211949]

private theorem segment77_8_eq : primesIn 211769 211969 = segment77_8 := by decide +kernel

private def segment77_9 : List ℕ := [211969, 211979, 211997, 212029, 212039, 212057, 212081, 212099, 212117, 212123, 212131, 212141, 212161, 212167]

private theorem segment77_9_eq : primesIn 211969 212169 = segment77_9 := by decide +kernel

private def segment77_10 : List ℕ := [212183, 212203, 212207, 212209, 212227, 212239, 212243, 212281, 212293, 212297, 212353]

private theorem segment77_10_eq : primesIn 212169 212369 = segment77_10 := by decide +kernel

private def segment77_11 : List ℕ := [212369, 212383, 212411, 212419, 212423, 212437, 212447, 212453, 212461, 212467, 212479, 212501, 212507, 212557, 212561]

private theorem segment77_11_eq : primesIn 212369 212569 = segment77_11 := by decide +kernel

private def segment77_12 : List ℕ := [212573, 212579, 212587, 212593, 212627, 212633, 212651, 212669, 212671, 212677, 212683, 212701]

private theorem segment77_12_eq : primesIn 212569 212769 = segment77_12 := by decide +kernel

private def segment77_13 : List ℕ := [212777, 212791, 212801, 212827, 212837, 212843, 212851, 212867, 212869, 212873, 212881, 212897, 212903, 212909, 212917, 212923]

private theorem segment77_13_eq : primesIn 212769 212969 = segment77_13 := by decide +kernel

private def segment77_14 : List ℕ := [212969, 212981, 212987]

private theorem segment77_14_eq : primesIn 212969 212999 = segment77_14 := by decide +kernel

private def primes77_14 : List ℕ := segment77_14

private theorem primes77_14_eq : primesIn 212969 212999 = primes77_14 :=
  segment77_14_eq

private def primes77_13 : List ℕ := segment77_13 ++ primes77_14

private theorem primes77_13_eq : primesIn 212769 212999 = primes77_13 := by
  unfold primes77_13
  exact primesIn_join_checked (a := 212769) (b := 212969) (c := 212999)
    (xs := segment77_13) (ys := primes77_14) (by decide) (by decide)
    segment77_13_eq primes77_14_eq

private def primes77_12 : List ℕ := segment77_12 ++ primes77_13

private theorem primes77_12_eq : primesIn 212569 212999 = primes77_12 := by
  unfold primes77_12
  exact primesIn_join_checked (a := 212569) (b := 212769) (c := 212999)
    (xs := segment77_12) (ys := primes77_13) (by decide) (by decide)
    segment77_12_eq primes77_13_eq

private def primes77_11 : List ℕ := segment77_11 ++ primes77_12

private theorem primes77_11_eq : primesIn 212369 212999 = primes77_11 := by
  unfold primes77_11
  exact primesIn_join_checked (a := 212369) (b := 212569) (c := 212999)
    (xs := segment77_11) (ys := primes77_12) (by decide) (by decide)
    segment77_11_eq primes77_12_eq

private def primes77_10 : List ℕ := segment77_10 ++ primes77_11

private theorem primes77_10_eq : primesIn 212169 212999 = primes77_10 := by
  unfold primes77_10
  exact primesIn_join_checked (a := 212169) (b := 212369) (c := 212999)
    (xs := segment77_10) (ys := primes77_11) (by decide) (by decide)
    segment77_10_eq primes77_11_eq

private def primes77_9 : List ℕ := segment77_9 ++ primes77_10

private theorem primes77_9_eq : primesIn 211969 212999 = primes77_9 := by
  unfold primes77_9
  exact primesIn_join_checked (a := 211969) (b := 212169) (c := 212999)
    (xs := segment77_9) (ys := primes77_10) (by decide) (by decide)
    segment77_9_eq primes77_10_eq

private def primes77_8 : List ℕ := segment77_8 ++ primes77_9

private theorem primes77_8_eq : primesIn 211769 212999 = primes77_8 := by
  unfold primes77_8
  exact primesIn_join_checked (a := 211769) (b := 211969) (c := 212999)
    (xs := segment77_8) (ys := primes77_9) (by decide) (by decide)
    segment77_8_eq primes77_9_eq

private def primes77_7 : List ℕ := segment77_7 ++ primes77_8

private theorem primes77_7_eq : primesIn 211569 212999 = primes77_7 := by
  unfold primes77_7
  exact primesIn_join_checked (a := 211569) (b := 211769) (c := 212999)
    (xs := segment77_7) (ys := primes77_8) (by decide) (by decide)
    segment77_7_eq primes77_8_eq

private def primes77_6 : List ℕ := segment77_6 ++ primes77_7

private theorem primes77_6_eq : primesIn 211369 212999 = primes77_6 := by
  unfold primes77_6
  exact primesIn_join_checked (a := 211369) (b := 211569) (c := 212999)
    (xs := segment77_6) (ys := primes77_7) (by decide) (by decide)
    segment77_6_eq primes77_7_eq

private def primes77_5 : List ℕ := segment77_5 ++ primes77_6

private theorem primes77_5_eq : primesIn 211169 212999 = primes77_5 := by
  unfold primes77_5
  exact primesIn_join_checked (a := 211169) (b := 211369) (c := 212999)
    (xs := segment77_5) (ys := primes77_6) (by decide) (by decide)
    segment77_5_eq primes77_6_eq

private def primes77_4 : List ℕ := segment77_4 ++ primes77_5

private theorem primes77_4_eq : primesIn 210969 212999 = primes77_4 := by
  unfold primes77_4
  exact primesIn_join_checked (a := 210969) (b := 211169) (c := 212999)
    (xs := segment77_4) (ys := primes77_5) (by decide) (by decide)
    segment77_4_eq primes77_5_eq

private def primes77_3 : List ℕ := segment77_3 ++ primes77_4

private theorem primes77_3_eq : primesIn 210769 212999 = primes77_3 := by
  unfold primes77_3
  exact primesIn_join_checked (a := 210769) (b := 210969) (c := 212999)
    (xs := segment77_3) (ys := primes77_4) (by decide) (by decide)
    segment77_3_eq primes77_4_eq

private def primes77_2 : List ℕ := segment77_2 ++ primes77_3

private theorem primes77_2_eq : primesIn 210569 212999 = primes77_2 := by
  unfold primes77_2
  exact primesIn_join_checked (a := 210569) (b := 210769) (c := 212999)
    (xs := segment77_2) (ys := primes77_3) (by decide) (by decide)
    segment77_2_eq primes77_3_eq

private def primes77_1 : List ℕ := segment77_1 ++ primes77_2

private theorem primes77_1_eq : primesIn 210369 212999 = primes77_1 := by
  unfold primes77_1
  exact primesIn_join_checked (a := 210369) (b := 210569) (c := 212999)
    (xs := segment77_1) (ys := primes77_2) (by decide) (by decide)
    segment77_1_eq primes77_2_eq

private def primes77_0 : List ℕ := segment77_0 ++ primes77_1

private theorem primes77_0_eq : primesIn 210169 212999 = primes77_0 := by
  unfold primes77_0
  exact primesIn_join_checked (a := 210169) (b := 210369) (c := 212999)
    (xs := segment77_0) (ys := primes77_1) (by decide) (by decide)
    segment77_0_eq primes77_1_eq

private def lengths77 : List ℕ := [2, 3, 1, 6, 2, 1, 3, 1, 2, 4, 1, 1, 2, 4, 3, 1, 2, 1, 1, 1, 1, 1, 3, 2, 1, 1, 3, 2, 1, 2, 1, 6, 1, 2, 1, 7, 2, 1, 2, 4, 7, 1, 3, 2, 3, 2, 1, 3, 1, 1, 4, 1, 1, 3, 1, 1, 2, 3, 3, 1, 2, 2, 3, 3, 7, 5, 2, 1, 2, 1, 1, 1, 4, 2, 1, 3, 1, 2, 1, 2, 1, 1, 1, 3, 5, 1, 2, 2, 4, 2, 1, 4, 1, 1, 2, 4, 4, 5, 1, 2]

theorem clusterBlock77 :
    VerifiedClusterBlock ⟨7500, 210169, some 210157⟩ ⟨7600, 212999, some 212987⟩ := by
  refine ⟨primes77_0, lengths77, primes77_0_eq, ?_, by decide +kernel⟩
  exact (encodedLengths_eq 7500 100 (by decide) (by decide +kernel)).trans (by decide +kernel)

private def segment78_0 : List ℕ := [212999, 213019, 213023, 213029, 213043, 213067, 213079, 213091, 213097, 213119, 213131, 213133, 213139, 213149, 213173, 213181, 213193]

private theorem segment78_0_eq : primesIn 212999 213199 = segment78_0 := by decide +kernel

private def segment78_1 : List ℕ := [213203, 213209, 213217, 213223, 213229, 213247, 213253, 213263, 213281, 213287, 213289, 213307, 213319, 213329, 213337, 213349, 213359, 213361, 213383, 213391, 213397]

private theorem segment78_1_eq : primesIn 213199 213399 = segment78_1 := by decide +kernel

private def segment78_2 : List ℕ := [213407, 213449, 213461, 213467, 213481, 213491, 213523, 213533, 213539, 213553, 213557, 213589]

private theorem segment78_2_eq : primesIn 213399 213599 = segment78_2 := by decide +kernel

private def segment78_3 : List ℕ := [213599, 213611, 213613, 213623, 213637, 213641, 213649, 213659, 213713, 213721, 213727, 213737, 213751, 213791]

private theorem segment78_3_eq : primesIn 213599 213799 = segment78_3 := by decide +kernel

private def segment78_4 : List ℕ := [213799, 213821, 213827, 213833, 213847, 213859, 213881, 213887, 213901, 213919, 213929, 213943, 213947, 213949, 213953, 213973, 213977, 213989]

private theorem segment78_4_eq : primesIn 213799 213999 = segment78_4 := by decide +kernel

private def segment78_5 : List ℕ := [214003, 214007, 214009, 214021, 214031, 214033, 214043, 214051, 214063, 214069, 214087, 214091, 214129, 214133, 214141, 214147, 214163, 214177, 214189]

private theorem segment78_5_eq : primesIn 213999 214199 = segment78_5 := by decide +kernel

private def segment78_6 : List ℕ := [214211, 214213, 214219, 214237, 214243, 214259, 214283, 214297, 214309, 214351, 214363, 214373, 214381, 214391]

private theorem segment78_6_eq : primesIn 214199 214399 = segment78_6 := by decide +kernel

private def segment78_7 : List ℕ := [214399, 214433, 214439, 214451, 214457, 214463, 214469, 214481, 214483, 214499, 214507, 214517, 214519, 214531, 214541, 214559, 214561, 214589]

private theorem segment78_7_eq : primesIn 214399 214599 = segment78_7 := by decide +kernel

private def segment78_8 : List ℕ := [214603, 214607, 214631, 214639, 214651, 214657, 214663, 214667, 214673, 214691, 214723, 214729, 214733, 214741, 214759, 214763, 214771, 214783, 214787, 214789]

private theorem segment78_8_eq : primesIn 214599 214799 = segment78_8 := by decide +kernel

private def segment78_9 : List ℕ := [214807, 214811, 214817, 214831, 214849, 214853, 214867, 214883, 214891, 214913, 214939, 214943, 214967, 214987, 214993]

private theorem segment78_9_eq : primesIn 214799 214999 = segment78_9 := by decide +kernel

private def segment78_10 : List ℕ := [215051, 215063, 215077, 215087, 215123, 215141, 215143, 215153, 215161, 215179, 215183, 215191, 215197]

private theorem segment78_10_eq : primesIn 214999 215199 = segment78_10 := by decide +kernel

private def segment78_11 : List ℕ := [215239, 215249, 215261, 215273, 215279, 215297, 215309, 215317, 215329, 215351, 215353, 215359, 215381, 215389, 215393]

private theorem segment78_11_eq : primesIn 215199 215399 = segment78_11 := by decide +kernel

private def segment78_12 : List ℕ := [215399, 215417, 215443, 215447, 215459, 215461, 215471, 215483, 215497, 215503, 215507, 215521, 215531, 215563, 215573, 215587]

private theorem segment78_12_eq : primesIn 215399 215599 = segment78_12 := by decide +kernel

private def segment78_13 : List ℕ := [215617, 215653, 215659, 215681, 215687, 215689, 215693]

private theorem segment78_13_eq : primesIn 215599 215723 = segment78_13 := by decide +kernel

private def primes78_13 : List ℕ := segment78_13

private theorem primes78_13_eq : primesIn 215599 215723 = primes78_13 :=
  segment78_13_eq

private def primes78_12 : List ℕ := segment78_12 ++ primes78_13

private theorem primes78_12_eq : primesIn 215399 215723 = primes78_12 := by
  unfold primes78_12
  exact primesIn_join_checked (a := 215399) (b := 215599) (c := 215723)
    (xs := segment78_12) (ys := primes78_13) (by decide) (by decide)
    segment78_12_eq primes78_13_eq

private def primes78_11 : List ℕ := segment78_11 ++ primes78_12

private theorem primes78_11_eq : primesIn 215199 215723 = primes78_11 := by
  unfold primes78_11
  exact primesIn_join_checked (a := 215199) (b := 215399) (c := 215723)
    (xs := segment78_11) (ys := primes78_12) (by decide) (by decide)
    segment78_11_eq primes78_12_eq

private def primes78_10 : List ℕ := segment78_10 ++ primes78_11

private theorem primes78_10_eq : primesIn 214999 215723 = primes78_10 := by
  unfold primes78_10
  exact primesIn_join_checked (a := 214999) (b := 215199) (c := 215723)
    (xs := segment78_10) (ys := primes78_11) (by decide) (by decide)
    segment78_10_eq primes78_11_eq

private def primes78_9 : List ℕ := segment78_9 ++ primes78_10

private theorem primes78_9_eq : primesIn 214799 215723 = primes78_9 := by
  unfold primes78_9
  exact primesIn_join_checked (a := 214799) (b := 214999) (c := 215723)
    (xs := segment78_9) (ys := primes78_10) (by decide) (by decide)
    segment78_9_eq primes78_10_eq

private def primes78_8 : List ℕ := segment78_8 ++ primes78_9

private theorem primes78_8_eq : primesIn 214599 215723 = primes78_8 := by
  unfold primes78_8
  exact primesIn_join_checked (a := 214599) (b := 214799) (c := 215723)
    (xs := segment78_8) (ys := primes78_9) (by decide) (by decide)
    segment78_8_eq primes78_9_eq

private def primes78_7 : List ℕ := segment78_7 ++ primes78_8

private theorem primes78_7_eq : primesIn 214399 215723 = primes78_7 := by
  unfold primes78_7
  exact primesIn_join_checked (a := 214399) (b := 214599) (c := 215723)
    (xs := segment78_7) (ys := primes78_8) (by decide) (by decide)
    segment78_7_eq primes78_8_eq

private def primes78_6 : List ℕ := segment78_6 ++ primes78_7

private theorem primes78_6_eq : primesIn 214199 215723 = primes78_6 := by
  unfold primes78_6
  exact primesIn_join_checked (a := 214199) (b := 214399) (c := 215723)
    (xs := segment78_6) (ys := primes78_7) (by decide) (by decide)
    segment78_6_eq primes78_7_eq

private def primes78_5 : List ℕ := segment78_5 ++ primes78_6

private theorem primes78_5_eq : primesIn 213999 215723 = primes78_5 := by
  unfold primes78_5
  exact primesIn_join_checked (a := 213999) (b := 214199) (c := 215723)
    (xs := segment78_5) (ys := primes78_6) (by decide) (by decide)
    segment78_5_eq primes78_6_eq

private def primes78_4 : List ℕ := segment78_4 ++ primes78_5

private theorem primes78_4_eq : primesIn 213799 215723 = primes78_4 := by
  unfold primes78_4
  exact primesIn_join_checked (a := 213799) (b := 213999) (c := 215723)
    (xs := segment78_4) (ys := primes78_5) (by decide) (by decide)
    segment78_4_eq primes78_5_eq

private def primes78_3 : List ℕ := segment78_3 ++ primes78_4

private theorem primes78_3_eq : primesIn 213599 215723 = primes78_3 := by
  unfold primes78_3
  exact primesIn_join_checked (a := 213599) (b := 213799) (c := 215723)
    (xs := segment78_3) (ys := primes78_4) (by decide) (by decide)
    segment78_3_eq primes78_4_eq

private def primes78_2 : List ℕ := segment78_2 ++ primes78_3

private theorem primes78_2_eq : primesIn 213399 215723 = primes78_2 := by
  unfold primes78_2
  exact primesIn_join_checked (a := 213399) (b := 213599) (c := 215723)
    (xs := segment78_2) (ys := primes78_3) (by decide) (by decide)
    segment78_2_eq primes78_3_eq

private def primes78_1 : List ℕ := segment78_1 ++ primes78_2

private theorem primes78_1_eq : primesIn 213199 215723 = primes78_1 := by
  unfold primes78_1
  exact primesIn_join_checked (a := 213199) (b := 213399) (c := 215723)
    (xs := segment78_1) (ys := primes78_2) (by decide) (by decide)
    segment78_1_eq primes78_2_eq

private def primes78_0 : List ℕ := segment78_0 ++ primes78_1

private theorem primes78_0_eq : primesIn 212999 215723 = primes78_0 := by
  unfold primes78_0
  exact primesIn_join_checked (a := 212999) (b := 213199) (c := 215723)
    (xs := segment78_0) (ys := primes78_1) (by decide) (by decide)
    segment78_0_eq primes78_1_eq

private def lengths78 : List ℕ := [1, 3, 1, 1, 1, 2, 1, 4, 2, 6, 3, 3, 1, 3, 3, 4, 1, 2, 2, 3, 2, 2, 3, 4, 4, 1, 2, 3, 1, 1, 2, 1, 2, 4, 2, 1, 3, 5, 2, 2, 4, 1, 1, 1, 3, 2, 1, 1, 1, 1, 1, 5, 2, 4, 2, 4, 2, 2, 1, 2, 2, 5, 1, 4, 3, 3, 3, 1, 2, 1, 2, 1, 2, 1, 2, 1, 1, 2, 1, 4, 4, 2, 1, 2, 1, 2, 1, 3, 4, 1, 2, 3, 1, 3, 2, 2, 1, 1, 2, 4]

theorem clusterBlock78 :
    VerifiedClusterBlock ⟨7600, 212999, some 212987⟩ ⟨7700, 215723, some 215693⟩ := by
  refine ⟨primes78_0, lengths78, primes78_0_eq, ?_, by decide +kernel⟩
  exact (encodedLengths_eq 7600 100 (by decide) (by decide +kernel)).trans (by decide +kernel)

private def segment79_0 : List ℕ := [215723, 215737, 215753, 215767, 215771, 215797, 215801, 215827, 215833, 215843, 215851, 215857, 215863, 215893, 215899, 215909, 215921]

private theorem segment79_0_eq : primesIn 215723 215923 = segment79_0 := by decide +kernel

private def segment79_1 : List ℕ := [215927, 215939, 215953, 215959, 215981, 215983, 216023, 216037, 216061, 216071, 216091, 216103, 216107, 216113, 216119]

private theorem segment79_1_eq : primesIn 215923 216123 = segment79_1 := by decide +kernel

private def segment79_2 : List ℕ := [216127, 216133, 216149, 216157, 216173, 216179, 216211, 216217, 216233, 216259, 216263, 216289, 216317, 216319]

private theorem segment79_2_eq : primesIn 216123 216323 = segment79_2 := by decide +kernel

private def segment79_3 : List ℕ := [216329, 216347, 216371, 216373, 216379, 216397, 216401, 216421, 216431, 216451, 216481, 216493, 216509]

private theorem segment79_3_eq : primesIn 216323 216523 = segment79_3 := by decide +kernel

private def segment79_4 : List ℕ := [216523, 216551, 216553, 216569, 216571, 216577, 216607, 216617, 216641, 216647, 216649, 216653, 216661, 216679, 216703, 216719]

private theorem segment79_4_eq : primesIn 216523 216723 = segment79_4 := by decide +kernel

private def segment79_5 : List ℕ := [216731, 216743, 216751, 216757, 216761, 216779, 216781, 216787, 216791, 216803, 216829, 216841, 216851, 216859, 216877, 216899, 216901, 216911, 216917, 216919]

private theorem segment79_5_eq : primesIn 216723 216923 = segment79_5 := by decide +kernel

private def segment79_6 : List ℕ := [216947, 216967, 216973, 216991, 217001, 217003, 217027, 217033, 217057, 217069, 217081, 217111, 217117, 217121]

private theorem segment79_6_eq : primesIn 216923 217123 = segment79_6 := by decide +kernel

private def segment79_7 : List ℕ := [217157, 217163, 217169, 217199, 217201, 217207, 217219, 217223, 217229, 217241, 217253, 217271, 217307, 217309, 217313, 217319]

private theorem segment79_7_eq : primesIn 217123 217323 = segment79_7 := by decide +kernel

private def segment79_8 : List ℕ := [217333, 217337, 217339, 217351, 217361, 217363, 217367, 217369, 217387, 217397, 217409, 217411, 217421, 217429, 217439, 217457, 217463, 217489, 217499, 217517, 217519]

private theorem segment79_8_eq : primesIn 217323 217523 = segment79_8 := by decide +kernel

private def segment79_9 : List ℕ := [217559, 217561, 217573, 217577, 217579, 217619, 217643, 217661, 217667, 217681, 217687, 217691, 217697, 217717]

private theorem segment79_9_eq : primesIn 217523 217723 = segment79_9 := by decide +kernel

private def segment79_10 : List ℕ := [217727, 217733, 217739, 217747, 217771, 217781, 217793, 217823, 217829, 217849, 217859, 217901, 217907, 217909]

private theorem segment79_10_eq : primesIn 217723 217923 = segment79_10 := by decide +kernel

private def segment79_11 : List ℕ := [217933, 217937, 217969, 217979, 217981, 218003, 218021, 218047, 218069, 218077, 218081, 218083, 218087, 218107, 218111, 218117]

private theorem segment79_11_eq : primesIn 217923 218123 = segment79_11 := by decide +kernel

private def segment79_12 : List ℕ := [218131, 218137, 218143, 218149, 218171, 218191, 218213, 218227, 218233, 218249, 218279, 218287]

private theorem segment79_12_eq : primesIn 218123 218323 = segment79_12 := by decide +kernel

private def segment79_13 : List ℕ := [218357, 218363, 218371, 218381, 218389, 218401, 218417, 218419, 218423, 218437, 218447, 218453, 218459, 218461, 218479]

private theorem segment79_13_eq : primesIn 218323 218509 = segment79_13 := by decide +kernel

private def primes79_13 : List ℕ := segment79_13

private theorem primes79_13_eq : primesIn 218323 218509 = primes79_13 :=
  segment79_13_eq

private def primes79_12 : List ℕ := segment79_12 ++ primes79_13

private theorem primes79_12_eq : primesIn 218123 218509 = primes79_12 := by
  unfold primes79_12
  exact primesIn_join_checked (a := 218123) (b := 218323) (c := 218509)
    (xs := segment79_12) (ys := primes79_13) (by decide) (by decide)
    segment79_12_eq primes79_13_eq

private def primes79_11 : List ℕ := segment79_11 ++ primes79_12

private theorem primes79_11_eq : primesIn 217923 218509 = primes79_11 := by
  unfold primes79_11
  exact primesIn_join_checked (a := 217923) (b := 218123) (c := 218509)
    (xs := segment79_11) (ys := primes79_12) (by decide) (by decide)
    segment79_11_eq primes79_12_eq

private def primes79_10 : List ℕ := segment79_10 ++ primes79_11

private theorem primes79_10_eq : primesIn 217723 218509 = primes79_10 := by
  unfold primes79_10
  exact primesIn_join_checked (a := 217723) (b := 217923) (c := 218509)
    (xs := segment79_10) (ys := primes79_11) (by decide) (by decide)
    segment79_10_eq primes79_11_eq

private def primes79_9 : List ℕ := segment79_9 ++ primes79_10

private theorem primes79_9_eq : primesIn 217523 218509 = primes79_9 := by
  unfold primes79_9
  exact primesIn_join_checked (a := 217523) (b := 217723) (c := 218509)
    (xs := segment79_9) (ys := primes79_10) (by decide) (by decide)
    segment79_9_eq primes79_10_eq

private def primes79_8 : List ℕ := segment79_8 ++ primes79_9

private theorem primes79_8_eq : primesIn 217323 218509 = primes79_8 := by
  unfold primes79_8
  exact primesIn_join_checked (a := 217323) (b := 217523) (c := 218509)
    (xs := segment79_8) (ys := primes79_9) (by decide) (by decide)
    segment79_8_eq primes79_9_eq

private def primes79_7 : List ℕ := segment79_7 ++ primes79_8

private theorem primes79_7_eq : primesIn 217123 218509 = primes79_7 := by
  unfold primes79_7
  exact primesIn_join_checked (a := 217123) (b := 217323) (c := 218509)
    (xs := segment79_7) (ys := primes79_8) (by decide) (by decide)
    segment79_7_eq primes79_8_eq

private def primes79_6 : List ℕ := segment79_6 ++ primes79_7

private theorem primes79_6_eq : primesIn 216923 218509 = primes79_6 := by
  unfold primes79_6
  exact primesIn_join_checked (a := 216923) (b := 217123) (c := 218509)
    (xs := segment79_6) (ys := primes79_7) (by decide) (by decide)
    segment79_6_eq primes79_7_eq

private def primes79_5 : List ℕ := segment79_5 ++ primes79_6

private theorem primes79_5_eq : primesIn 216723 218509 = primes79_5 := by
  unfold primes79_5
  exact primesIn_join_checked (a := 216723) (b := 216923) (c := 218509)
    (xs := segment79_5) (ys := primes79_6) (by decide) (by decide)
    segment79_5_eq primes79_6_eq

private def primes79_4 : List ℕ := segment79_4 ++ primes79_5

private theorem primes79_4_eq : primesIn 216523 218509 = primes79_4 := by
  unfold primes79_4
  exact primesIn_join_checked (a := 216523) (b := 216723) (c := 218509)
    (xs := segment79_4) (ys := primes79_5) (by decide) (by decide)
    segment79_4_eq primes79_5_eq

private def primes79_3 : List ℕ := segment79_3 ++ primes79_4

private theorem primes79_3_eq : primesIn 216323 218509 = primes79_3 := by
  unfold primes79_3
  exact primesIn_join_checked (a := 216323) (b := 216523) (c := 218509)
    (xs := segment79_3) (ys := primes79_4) (by decide) (by decide)
    segment79_3_eq primes79_4_eq

private def primes79_2 : List ℕ := segment79_2 ++ primes79_3

private theorem primes79_2_eq : primesIn 216123 218509 = primes79_2 := by
  unfold primes79_2
  exact primesIn_join_checked (a := 216123) (b := 216323) (c := 218509)
    (xs := segment79_2) (ys := primes79_3) (by decide) (by decide)
    segment79_2_eq primes79_3_eq

private def primes79_1 : List ℕ := segment79_1 ++ primes79_2

private theorem primes79_1_eq : primesIn 215923 218509 = primes79_1 := by
  unfold primes79_1
  exact primesIn_join_checked (a := 215923) (b := 216123) (c := 218509)
    (xs := segment79_1) (ys := primes79_2) (by decide) (by decide)
    segment79_1_eq primes79_2_eq

private def primes79_0 : List ℕ := segment79_0 ++ primes79_1

private theorem primes79_0_eq : primesIn 215723 218509 = primes79_0 := by
  unfold primes79_0
  exact primesIn_join_checked (a := 215723) (b := 215923) (c := 218509)
    (xs := segment79_0) (ys := primes79_1) (by decide) (by decide)
    segment79_0_eq primes79_1_eq

private def lengths79 : List ℕ := [1, 1, 1, 2, 2, 6, 3, 2, 1, 2, 2, 1, 1, 2, 1, 6, 2, 2, 2, 1, 2, 1, 3, 1, 3, 2, 2, 1, 1, 1, 1, 1, 2, 3, 2, 5, 1, 1, 1, 1, 4, 4, 1, 1, 3, 1, 5, 1, 2, 3, 2, 1, 1, 1, 3, 3, 3, 3, 1, 1, 1, 4, 3, 5, 2, 5, 2, 2, 2, 2, 3, 1, 1, 2, 4, 5, 2, 1, 2, 2, 3, 2, 3, 1, 1, 1, 5, 3, 4, 1, 1, 1, 2, 1, 2, 5, 1, 3, 5, 1]

theorem clusterBlock79 :
    VerifiedClusterBlock ⟨7700, 215723, some 215693⟩ ⟨7800, 218509, some 218479⟩ := by
  refine ⟨primes79_0, lengths79, primes79_0_eq, ?_, by decide +kernel⟩
  exact (encodedLengths_eq 7700 100 (by decide) (by decide +kernel)).trans (by decide +kernel)
