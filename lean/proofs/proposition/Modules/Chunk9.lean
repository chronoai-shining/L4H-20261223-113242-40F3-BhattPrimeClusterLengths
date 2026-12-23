import Blocks

private def segment45_0 : List ℕ := [121661, 121687, 121697, 121711, 121721, 121727, 121763, 121787, 121789, 121843, 121853]

private theorem segment45_0_eq : primesIn 121661 121861 = segment45_0 := by decide +kernel

private def segment45_1 : List ℕ := [121867, 121883, 121889, 121909, 121921, 121931, 121937, 121949, 121951, 121963, 121967, 121993, 121997, 122011, 122021, 122027, 122029, 122033, 122039, 122041, 122051, 122053]

private theorem segment45_1_eq : primesIn 121861 122061 = segment45_1 := by decide +kernel

private def segment45_2 : List ℕ := [122069, 122081, 122099, 122117, 122131, 122147, 122149, 122167, 122173, 122201, 122203, 122207, 122209, 122219, 122231, 122251]

private theorem segment45_2_eq : primesIn 122061 122261 = segment45_2 := by decide +kernel

private def segment45_3 : List ℕ := [122263, 122267, 122273, 122279, 122299, 122321, 122323, 122327, 122347, 122363, 122387, 122389, 122393, 122399, 122401, 122443, 122449, 122453]

private theorem segment45_3_eq : primesIn 122261 122461 = segment45_3 := by decide +kernel

private def segment45_4 : List ℕ := [122471, 122477, 122489, 122497, 122501, 122503, 122509, 122527, 122533, 122557, 122561, 122579, 122597, 122599, 122609, 122611, 122651, 122653]

private theorem segment45_4_eq : primesIn 122461 122661 = segment45_4 := by decide +kernel

private def segment45_5 : List ℕ := [122663, 122693, 122701, 122719, 122741, 122743, 122753, 122761, 122777, 122789, 122819, 122827, 122833, 122839, 122849]

private theorem segment45_5_eq : primesIn 122661 122861 = segment45_5 := by decide +kernel

private def segment45_6 : List ℕ := [122861, 122867, 122869, 122887, 122891, 122921, 122929, 122939, 122953, 122957, 122963, 122971, 123001, 123007, 123017, 123031, 123049, 123059]

private theorem segment45_6_eq : primesIn 122861 123061 = segment45_6 := by decide +kernel

private def segment45_7 : List ℕ := [123077, 123083, 123091, 123113, 123121, 123127, 123143, 123169, 123191, 123203, 123209, 123217, 123229, 123239, 123259]

private theorem segment45_7_eq : primesIn 123061 123261 = segment45_7 := by decide +kernel

private def segment45_8 : List ℕ := [123269, 123289, 123307, 123311, 123323, 123341, 123373, 123377, 123379, 123397, 123401, 123407, 123419, 123427, 123433, 123439, 123449, 123457]

private theorem segment45_8_eq : primesIn 123261 123461 = segment45_8 := by decide +kernel

private def segment45_9 : List ℕ := [123479, 123491, 123493, 123499, 123503, 123517, 123527, 123547, 123551, 123553, 123581, 123583, 123593, 123601, 123619, 123631, 123637, 123653]

private theorem segment45_9_eq : primesIn 123461 123661 = segment45_9 := by decide +kernel

private def segment45_10 : List ℕ := [123661, 123667, 123677, 123701, 123707, 123719, 123727, 123731, 123733, 123737, 123757, 123787, 123791, 123803, 123817, 123821, 123829, 123833, 123853]

private theorem segment45_10_eq : primesIn 123661 123861 = segment45_10 := by decide +kernel

private def segment45_11 : List ℕ := [123863, 123887, 123911, 123923, 123931, 123941, 123953, 123973, 123979, 123983, 123989, 123997, 124001, 124021]

private theorem segment45_11_eq : primesIn 123861 124061 = segment45_11 := by decide +kernel

private def segment45_12 : List ℕ := [124067, 124087, 124097, 124121, 124123, 124133, 124139, 124147, 124153, 124171, 124181, 124183, 124193, 124199, 124213, 124231, 124247, 124249]

private theorem segment45_12_eq : primesIn 124061 124261 = segment45_12 := by decide +kernel

private def segment45_13 : List ℕ := [124277, 124291, 124297, 124301, 124303, 124309, 124337, 124339, 124343, 124349, 124351, 124363, 124367, 124427, 124429, 124433, 124447]

private theorem segment45_13_eq : primesIn 124261 124459 = segment45_13 := by decide +kernel

private def primes45_13 : List ℕ := segment45_13

private theorem primes45_13_eq : primesIn 124261 124459 = primes45_13 :=
  segment45_13_eq

private def primes45_12 : List ℕ := segment45_12 ++ primes45_13

private theorem primes45_12_eq : primesIn 124061 124459 = primes45_12 := by
  unfold primes45_12
  exact primesIn_join_checked (a := 124061) (b := 124261) (c := 124459)
    (xs := segment45_12) (ys := primes45_13) (by decide) (by decide)
    segment45_12_eq primes45_13_eq

private def primes45_11 : List ℕ := segment45_11 ++ primes45_12

private theorem primes45_11_eq : primesIn 123861 124459 = primes45_11 := by
  unfold primes45_11
  exact primesIn_join_checked (a := 123861) (b := 124061) (c := 124459)
    (xs := segment45_11) (ys := primes45_12) (by decide) (by decide)
    segment45_11_eq primes45_12_eq

private def primes45_10 : List ℕ := segment45_10 ++ primes45_11

private theorem primes45_10_eq : primesIn 123661 124459 = primes45_10 := by
  unfold primes45_10
  exact primesIn_join_checked (a := 123661) (b := 123861) (c := 124459)
    (xs := segment45_10) (ys := primes45_11) (by decide) (by decide)
    segment45_10_eq primes45_11_eq

private def primes45_9 : List ℕ := segment45_9 ++ primes45_10

private theorem primes45_9_eq : primesIn 123461 124459 = primes45_9 := by
  unfold primes45_9
  exact primesIn_join_checked (a := 123461) (b := 123661) (c := 124459)
    (xs := segment45_9) (ys := primes45_10) (by decide) (by decide)
    segment45_9_eq primes45_10_eq

private def primes45_8 : List ℕ := segment45_8 ++ primes45_9

private theorem primes45_8_eq : primesIn 123261 124459 = primes45_8 := by
  unfold primes45_8
  exact primesIn_join_checked (a := 123261) (b := 123461) (c := 124459)
    (xs := segment45_8) (ys := primes45_9) (by decide) (by decide)
    segment45_8_eq primes45_9_eq

private def primes45_7 : List ℕ := segment45_7 ++ primes45_8

private theorem primes45_7_eq : primesIn 123061 124459 = primes45_7 := by
  unfold primes45_7
  exact primesIn_join_checked (a := 123061) (b := 123261) (c := 124459)
    (xs := segment45_7) (ys := primes45_8) (by decide) (by decide)
    segment45_7_eq primes45_8_eq

private def primes45_6 : List ℕ := segment45_6 ++ primes45_7

private theorem primes45_6_eq : primesIn 122861 124459 = primes45_6 := by
  unfold primes45_6
  exact primesIn_join_checked (a := 122861) (b := 123061) (c := 124459)
    (xs := segment45_6) (ys := primes45_7) (by decide) (by decide)
    segment45_6_eq primes45_7_eq

private def primes45_5 : List ℕ := segment45_5 ++ primes45_6

private theorem primes45_5_eq : primesIn 122661 124459 = primes45_5 := by
  unfold primes45_5
  exact primesIn_join_checked (a := 122661) (b := 122861) (c := 124459)
    (xs := segment45_5) (ys := primes45_6) (by decide) (by decide)
    segment45_5_eq primes45_6_eq

private def primes45_4 : List ℕ := segment45_4 ++ primes45_5

private theorem primes45_4_eq : primesIn 122461 124459 = primes45_4 := by
  unfold primes45_4
  exact primesIn_join_checked (a := 122461) (b := 122661) (c := 124459)
    (xs := segment45_4) (ys := primes45_5) (by decide) (by decide)
    segment45_4_eq primes45_5_eq

private def primes45_3 : List ℕ := segment45_3 ++ primes45_4

private theorem primes45_3_eq : primesIn 122261 124459 = primes45_3 := by
  unfold primes45_3
  exact primesIn_join_checked (a := 122261) (b := 122461) (c := 124459)
    (xs := segment45_3) (ys := primes45_4) (by decide) (by decide)
    segment45_3_eq primes45_4_eq

private def primes45_2 : List ℕ := segment45_2 ++ primes45_3

private theorem primes45_2_eq : primesIn 122061 124459 = primes45_2 := by
  unfold primes45_2
  exact primesIn_join_checked (a := 122061) (b := 122261) (c := 124459)
    (xs := segment45_2) (ys := primes45_3) (by decide) (by decide)
    segment45_2_eq primes45_3_eq

private def primes45_1 : List ℕ := segment45_1 ++ primes45_2

private theorem primes45_1_eq : primesIn 121861 124459 = primes45_1 := by
  unfold primes45_1
  exact primesIn_join_checked (a := 121861) (b := 122061) (c := 124459)
    (xs := segment45_1) (ys := primes45_2) (by decide) (by decide)
    segment45_1_eq primes45_2_eq

private def primes45_0 : List ℕ := segment45_0 ++ primes45_1

private theorem primes45_0_eq : primesIn 121661 124459 = primes45_0 := by
  unfold primes45_0
  exact primesIn_join_checked (a := 121661) (b := 121861) (c := 124459)
    (xs := segment45_0) (ys := primes45_1) (by decide) (by decide)
    segment45_0_eq primes45_1_eq

private def lengths45 : List ℕ := [1, 2, 3, 1, 2, 2, 1, 2, 1, 3, 2, 2, 2, 9, 1, 1, 1, 1, 1, 2, 2, 5, 1, 1, 4, 1, 3, 1, 1, 5, 3, 2, 5, 2, 2, 1, 4, 3, 2, 1, 4, 1, 1, 5, 3, 2, 3, 4, 3, 1, 2, 3, 3, 1, 1, 1, 3, 2, 2, 1, 2, 1, 1, 3, 3, 6, 1, 4, 2, 3, 4, 1, 2, 4, 2, 5, 1, 2, 1, 4, 2, 1, 1, 3, 1, 6, 1, 1, 2, 6, 5, 1, 1, 2, 1, 5, 5, 2, 3, 1]

theorem clusterBlock45 :
    VerifiedClusterBlock ⟨4300, 121661, some 121637⟩ ⟨4400, 124459, some 124447⟩ := by
  refine ⟨primes45_0, lengths45, primes45_0_eq, ?_, by decide +kernel⟩
  exact (encodedLengths_eq 4300 100 (by decide) (by decide +kernel)).trans (by decide +kernel)

private def segment46_0 : List ℕ := [124459, 124471, 124477, 124489, 124493, 124513, 124529, 124541, 124543, 124561, 124567, 124577, 124601, 124633, 124643]

private theorem segment46_0_eq : primesIn 124459 124659 = segment46_0 := by decide +kernel

private def segment46_1 : List ℕ := [124669, 124673, 124679, 124693, 124699, 124703, 124717, 124721, 124739, 124753, 124759, 124769, 124771, 124777, 124781, 124783, 124793, 124799, 124819, 124823, 124847, 124853]

private theorem segment46_1_eq : primesIn 124659 124859 = segment46_1 := by decide +kernel

private def segment46_2 : List ℕ := [124897, 124907, 124909, 124919, 124951, 124979, 124981, 124987, 124991, 125003, 125017, 125029, 125053]

private theorem segment46_2_eq : primesIn 124859 125059 = segment46_2 := by decide +kernel

private def segment46_3 : List ℕ := [125063, 125093, 125101, 125107, 125113, 125117, 125119, 125131, 125141, 125149, 125183, 125197, 125201, 125207, 125219, 125221, 125231, 125243]

private theorem segment46_3_eq : primesIn 125059 125259 = segment46_3 := by decide +kernel

private def segment46_4 : List ℕ := [125261, 125269, 125287, 125299, 125303, 125311, 125329, 125339, 125353, 125371, 125383, 125387, 125399, 125407, 125423, 125429, 125441, 125453]

private theorem segment46_4_eq : primesIn 125259 125459 = segment46_4 := by decide +kernel

private def segment46_5 : List ℕ := [125471, 125497, 125507, 125509, 125527, 125539, 125551, 125591, 125597, 125617, 125621, 125627, 125639, 125641, 125651]

private theorem segment46_5_eq : primesIn 125459 125659 = segment46_5 := by decide +kernel

private def segment46_6 : List ℕ := [125659, 125669, 125683, 125687, 125693, 125707, 125711, 125717, 125731, 125737, 125743, 125753, 125777, 125789, 125791, 125803, 125813, 125821]

private theorem segment46_6_eq : primesIn 125659 125859 = segment46_6 := by decide +kernel

private def segment46_7 : List ℕ := [125863, 125887, 125897, 125899, 125921, 125927, 125929, 125933, 125941, 125959, 125963, 126001, 126011, 126013, 126019, 126023, 126031, 126037, 126041, 126047]

private theorem segment46_7_eq : primesIn 125859 126059 = segment46_7 := by decide +kernel

private def segment46_8 : List ℕ := [126067, 126079, 126097, 126107, 126127, 126131, 126143, 126151, 126173, 126199, 126211, 126223, 126227, 126229, 126233, 126241, 126257]

private theorem segment46_8_eq : primesIn 126059 126259 = segment46_8 := by decide +kernel

private def segment46_9 : List ℕ := [126271, 126307, 126311, 126317, 126323, 126337, 126341, 126349, 126359, 126397, 126421, 126433, 126443, 126457]

private theorem segment46_9_eq : primesIn 126259 126459 = segment46_9 := by decide +kernel

private def segment46_10 : List ℕ := [126461, 126473, 126481, 126487, 126491, 126493, 126499, 126517, 126541, 126547, 126551, 126583, 126601, 126611, 126613, 126631, 126641, 126653]

private theorem segment46_10_eq : primesIn 126459 126659 = segment46_10 := by decide +kernel

private def segment46_11 : List ℕ := [126683, 126691, 126703, 126713, 126719, 126733, 126739, 126743, 126751, 126757, 126761, 126781, 126823, 126827, 126839, 126851, 126857]

private theorem segment46_11_eq : primesIn 126659 126859 = segment46_11 := by decide +kernel

private def segment46_12 : List ℕ := [126859, 126913, 126923, 126943, 126949, 126961, 126967, 126989, 127031, 127033, 127037, 127051]

private theorem segment46_12_eq : primesIn 126859 127059 = segment46_12 := by decide +kernel

private def segment46_13 : List ℕ := [127079, 127081, 127103, 127123, 127133, 127139, 127157, 127163]

private theorem segment46_13_eq : primesIn 127059 127189 = segment46_13 := by decide +kernel

private def primes46_13 : List ℕ := segment46_13

private theorem primes46_13_eq : primesIn 127059 127189 = primes46_13 :=
  segment46_13_eq

private def primes46_12 : List ℕ := segment46_12 ++ primes46_13

private theorem primes46_12_eq : primesIn 126859 127189 = primes46_12 := by
  unfold primes46_12
  exact primesIn_join_checked (a := 126859) (b := 127059) (c := 127189)
    (xs := segment46_12) (ys := primes46_13) (by decide) (by decide)
    segment46_12_eq primes46_13_eq

private def primes46_11 : List ℕ := segment46_11 ++ primes46_12

private theorem primes46_11_eq : primesIn 126659 127189 = primes46_11 := by
  unfold primes46_11
  exact primesIn_join_checked (a := 126659) (b := 126859) (c := 127189)
    (xs := segment46_11) (ys := primes46_12) (by decide) (by decide)
    segment46_11_eq primes46_12_eq

private def primes46_10 : List ℕ := segment46_10 ++ primes46_11

private theorem primes46_10_eq : primesIn 126459 127189 = primes46_10 := by
  unfold primes46_10
  exact primesIn_join_checked (a := 126459) (b := 126659) (c := 127189)
    (xs := segment46_10) (ys := primes46_11) (by decide) (by decide)
    segment46_10_eq primes46_11_eq

private def primes46_9 : List ℕ := segment46_9 ++ primes46_10

private theorem primes46_9_eq : primesIn 126259 127189 = primes46_9 := by
  unfold primes46_9
  exact primesIn_join_checked (a := 126259) (b := 126459) (c := 127189)
    (xs := segment46_9) (ys := primes46_10) (by decide) (by decide)
    segment46_9_eq primes46_10_eq

private def primes46_8 : List ℕ := segment46_8 ++ primes46_9

private theorem primes46_8_eq : primesIn 126059 127189 = primes46_8 := by
  unfold primes46_8
  exact primesIn_join_checked (a := 126059) (b := 126259) (c := 127189)
    (xs := segment46_8) (ys := primes46_9) (by decide) (by decide)
    segment46_8_eq primes46_9_eq

private def primes46_7 : List ℕ := segment46_7 ++ primes46_8

private theorem primes46_7_eq : primesIn 125859 127189 = primes46_7 := by
  unfold primes46_7
  exact primesIn_join_checked (a := 125859) (b := 126059) (c := 127189)
    (xs := segment46_7) (ys := primes46_8) (by decide) (by decide)
    segment46_7_eq primes46_8_eq

private def primes46_6 : List ℕ := segment46_6 ++ primes46_7

private theorem primes46_6_eq : primesIn 125659 127189 = primes46_6 := by
  unfold primes46_6
  exact primesIn_join_checked (a := 125659) (b := 125859) (c := 127189)
    (xs := segment46_6) (ys := primes46_7) (by decide) (by decide)
    segment46_6_eq primes46_7_eq

private def primes46_5 : List ℕ := segment46_5 ++ primes46_6

private theorem primes46_5_eq : primesIn 125459 127189 = primes46_5 := by
  unfold primes46_5
  exact primesIn_join_checked (a := 125459) (b := 125659) (c := 127189)
    (xs := segment46_5) (ys := primes46_6) (by decide) (by decide)
    segment46_5_eq primes46_6_eq

private def primes46_4 : List ℕ := segment46_4 ++ primes46_5

private theorem primes46_4_eq : primesIn 125259 127189 = primes46_4 := by
  unfold primes46_4
  exact primesIn_join_checked (a := 125259) (b := 125459) (c := 127189)
    (xs := segment46_4) (ys := primes46_5) (by decide) (by decide)
    segment46_4_eq primes46_5_eq

private def primes46_3 : List ℕ := segment46_3 ++ primes46_4

private theorem primes46_3_eq : primesIn 125059 127189 = primes46_3 := by
  unfold primes46_3
  exact primesIn_join_checked (a := 125059) (b := 125259) (c := 127189)
    (xs := segment46_3) (ys := primes46_4) (by decide) (by decide)
    segment46_3_eq primes46_4_eq

private def primes46_2 : List ℕ := segment46_2 ++ primes46_3

private theorem primes46_2_eq : primesIn 124859 127189 = primes46_2 := by
  unfold primes46_2
  exact primesIn_join_checked (a := 124859) (b := 125059) (c := 127189)
    (xs := segment46_2) (ys := primes46_3) (by decide) (by decide)
    segment46_2_eq primes46_3_eq

private def primes46_1 : List ℕ := segment46_1 ++ primes46_2

private theorem primes46_1_eq : primesIn 124659 127189 = primes46_1 := by
  unfold primes46_1
  exact primesIn_join_checked (a := 124659) (b := 124859) (c := 127189)
    (xs := segment46_1) (ys := primes46_2) (by decide) (by decide)
    segment46_1_eq primes46_2_eq

private def primes46_0 : List ℕ := segment46_0 ++ primes46_1

private theorem primes46_0_eq : primesIn 124459 127189 = primes46_0 := by
  unfold primes46_0
  exact primesIn_join_checked (a := 124459) (b := 124659) (c := 127189)
    (xs := segment46_0) (ys := primes46_1) (by decide) (by decide)
    segment46_0_eq primes46_1_eq

private def lengths46 : List ℕ := [1, 2, 2, 1, 1, 2, 3, 1, 2, 3, 3, 2, 1, 9, 2, 2, 4, 1, 4, 1, 1, 1, 2, 6, 3, 1, 3, 3, 1, 2, 1, 3, 2, 1, 1, 2, 2, 2, 1, 1, 1, 3, 1, 1, 1, 2, 3, 5, 3, 3, 4, 1, 2, 3, 1, 3, 5, 2, 9, 1, 1, 2, 2, 2, 1, 1, 1, 5, 1, 1, 4, 4, 1, 1, 2, 2, 6, 1, 3, 1, 3, 2, 1, 2, 3, 6, 1, 2, 1, 3, 2, 2, 2, 1, 3, 1, 2, 1, 3, 2]

theorem clusterBlock46 :
    VerifiedClusterBlock ⟨4400, 124459, some 124447⟩ ⟨4500, 127189, some 127163⟩ := by
  refine ⟨primes46_0, lengths46, primes46_0_eq, ?_, by decide +kernel⟩
  exact (encodedLengths_eq 4400 100 (by decide) (by decide +kernel)).trans (by decide +kernel)

private def segment47_0 : List ℕ := [127189, 127207, 127217, 127219, 127241, 127247, 127249, 127261, 127271, 127277, 127289, 127291, 127297, 127301, 127321, 127331, 127343, 127363, 127373]

private theorem segment47_0_eq : primesIn 127189 127389 = segment47_0 := by decide +kernel

private def segment47_1 : List ℕ := [127399, 127403, 127423, 127447, 127453, 127481, 127487, 127493, 127507, 127529, 127541, 127549, 127579, 127583]

private theorem segment47_1_eq : primesIn 127389 127589 = segment47_1 := by decide +kernel

private def segment47_2 : List ℕ := [127591, 127597, 127601, 127607, 127609, 127637, 127643, 127649, 127657, 127663, 127669, 127679, 127681, 127691, 127703, 127709, 127711, 127717, 127727, 127733, 127739, 127747, 127763, 127781]

private theorem segment47_2_eq : primesIn 127589 127789 = segment47_2 := by decide +kernel

private def segment47_3 : List ℕ := [127807, 127817, 127819, 127837, 127843, 127849, 127859, 127867, 127873, 127877, 127913, 127921, 127931, 127951, 127973, 127979]

private theorem segment47_3_eq : primesIn 127789 127989 = segment47_3 := by decide +kernel

private def segment47_4 : List ℕ := [127997, 128021, 128033, 128047, 128053, 128099, 128111, 128113, 128119, 128147, 128153, 128159, 128173]

private theorem segment47_4_eq : primesIn 127989 128189 = segment47_4 := by decide +kernel

private def segment47_5 : List ℕ := [128189, 128201, 128203, 128213, 128221, 128237, 128239, 128257, 128273, 128287, 128291, 128311, 128321, 128327, 128339, 128341, 128347, 128351, 128377]

private theorem segment47_5_eq : primesIn 128189 128389 = segment47_5 := by decide +kernel

private def segment47_6 : List ℕ := [128389, 128393, 128399, 128411, 128413, 128431, 128437, 128449, 128461, 128467, 128473, 128477, 128483, 128489, 128509, 128519, 128521, 128549, 128551, 128563]

private theorem segment47_6_eq : primesIn 128389 128589 = segment47_6 := by decide +kernel

private def segment47_7 : List ℕ := [128591, 128599, 128603, 128621, 128629, 128657, 128659, 128663, 128669, 128677, 128683, 128693, 128717, 128747, 128749, 128761, 128767]

private theorem segment47_7_eq : primesIn 128589 128789 = segment47_7 := by decide +kernel

private def segment47_8 : List ℕ := [128813, 128819, 128831, 128833, 128837, 128857, 128861, 128873, 128879, 128903, 128923, 128939, 128941, 128951, 128959, 128969, 128971, 128981, 128983, 128987]

private theorem segment47_8_eq : primesIn 128789 128989 = segment47_8 := by decide +kernel

private def segment47_9 : List ℕ := [128993, 129001, 129011, 129023, 129037, 129049, 129061, 129083, 129089, 129097, 129113, 129119, 129121, 129127, 129169, 129187]

private theorem segment47_9_eq : primesIn 128989 129189 = segment47_9 := by decide +kernel

private def segment47_10 : List ℕ := [129193, 129197, 129209, 129221, 129223, 129229, 129263, 129277, 129281, 129287, 129289, 129293, 129313, 129341, 129347, 129361, 129379]

private theorem segment47_10_eq : primesIn 129189 129389 = segment47_10 := by decide +kernel

private def segment47_11 : List ℕ := [129401, 129403, 129419, 129439, 129443, 129449, 129457, 129461, 129469, 129491, 129497, 129499, 129509, 129517, 129527, 129529, 129533, 129539, 129553, 129581, 129587]

private theorem segment47_11_eq : primesIn 129389 129589 = segment47_11 := by decide +kernel

private def segment47_12 : List ℕ := [129589, 129593, 129607, 129629, 129631, 129641, 129643, 129671, 129707, 129719, 129733, 129737, 129749, 129757, 129763, 129769]

private theorem segment47_12_eq : primesIn 129589 129789 = segment47_12 := by decide +kernel

private def segment47_13 : List ℕ := [129793, 129803, 129841, 129853, 129887, 129893, 129901, 129917, 129919, 129937, 129953, 129959, 129967, 129971]

private theorem segment47_13_eq : primesIn 129789 129989 = segment47_13 := by decide +kernel

private def segment47_14 : List ℕ := [130003]

private theorem segment47_14_eq : primesIn 129989 130021 = segment47_14 := by decide +kernel

private def primes47_14 : List ℕ := segment47_14

private theorem primes47_14_eq : primesIn 129989 130021 = primes47_14 :=
  segment47_14_eq

private def primes47_13 : List ℕ := segment47_13 ++ primes47_14

private theorem primes47_13_eq : primesIn 129789 130021 = primes47_13 := by
  unfold primes47_13
  exact primesIn_join_checked (a := 129789) (b := 129989) (c := 130021)
    (xs := segment47_13) (ys := primes47_14) (by decide) (by decide)
    segment47_13_eq primes47_14_eq

private def primes47_12 : List ℕ := segment47_12 ++ primes47_13

private theorem primes47_12_eq : primesIn 129589 130021 = primes47_12 := by
  unfold primes47_12
  exact primesIn_join_checked (a := 129589) (b := 129789) (c := 130021)
    (xs := segment47_12) (ys := primes47_13) (by decide) (by decide)
    segment47_12_eq primes47_13_eq

private def primes47_11 : List ℕ := segment47_11 ++ primes47_12

private theorem primes47_11_eq : primesIn 129389 130021 = primes47_11 := by
  unfold primes47_11
  exact primesIn_join_checked (a := 129389) (b := 129589) (c := 130021)
    (xs := segment47_11) (ys := primes47_12) (by decide) (by decide)
    segment47_11_eq primes47_12_eq

private def primes47_10 : List ℕ := segment47_10 ++ primes47_11

private theorem primes47_10_eq : primesIn 129189 130021 = primes47_10 := by
  unfold primes47_10
  exact primesIn_join_checked (a := 129189) (b := 129389) (c := 130021)
    (xs := segment47_10) (ys := primes47_11) (by decide) (by decide)
    segment47_10_eq primes47_11_eq

private def primes47_9 : List ℕ := segment47_9 ++ primes47_10

private theorem primes47_9_eq : primesIn 128989 130021 = primes47_9 := by
  unfold primes47_9
  exact primesIn_join_checked (a := 128989) (b := 129189) (c := 130021)
    (xs := segment47_9) (ys := primes47_10) (by decide) (by decide)
    segment47_9_eq primes47_10_eq

private def primes47_8 : List ℕ := segment47_8 ++ primes47_9

private theorem primes47_8_eq : primesIn 128789 130021 = primes47_8 := by
  unfold primes47_8
  exact primesIn_join_checked (a := 128789) (b := 128989) (c := 130021)
    (xs := segment47_8) (ys := primes47_9) (by decide) (by decide)
    segment47_8_eq primes47_9_eq

private def primes47_7 : List ℕ := segment47_7 ++ primes47_8

private theorem primes47_7_eq : primesIn 128589 130021 = primes47_7 := by
  unfold primes47_7
  exact primesIn_join_checked (a := 128589) (b := 128789) (c := 130021)
    (xs := segment47_7) (ys := primes47_8) (by decide) (by decide)
    segment47_7_eq primes47_8_eq

private def primes47_6 : List ℕ := segment47_6 ++ primes47_7

private theorem primes47_6_eq : primesIn 128389 130021 = primes47_6 := by
  unfold primes47_6
  exact primesIn_join_checked (a := 128389) (b := 128589) (c := 130021)
    (xs := segment47_6) (ys := primes47_7) (by decide) (by decide)
    segment47_6_eq primes47_7_eq

private def primes47_5 : List ℕ := segment47_5 ++ primes47_6

private theorem primes47_5_eq : primesIn 128189 130021 = primes47_5 := by
  unfold primes47_5
  exact primesIn_join_checked (a := 128189) (b := 128389) (c := 130021)
    (xs := segment47_5) (ys := primes47_6) (by decide) (by decide)
    segment47_5_eq primes47_6_eq

private def primes47_4 : List ℕ := segment47_4 ++ primes47_5

private theorem primes47_4_eq : primesIn 127989 130021 = primes47_4 := by
  unfold primes47_4
  exact primesIn_join_checked (a := 127989) (b := 128189) (c := 130021)
    (xs := segment47_4) (ys := primes47_5) (by decide) (by decide)
    segment47_4_eq primes47_5_eq

private def primes47_3 : List ℕ := segment47_3 ++ primes47_4

private theorem primes47_3_eq : primesIn 127789 130021 = primes47_3 := by
  unfold primes47_3
  exact primesIn_join_checked (a := 127789) (b := 127989) (c := 130021)
    (xs := segment47_3) (ys := primes47_4) (by decide) (by decide)
    segment47_3_eq primes47_4_eq

private def primes47_2 : List ℕ := segment47_2 ++ primes47_3

private theorem primes47_2_eq : primesIn 127589 130021 = primes47_2 := by
  unfold primes47_2
  exact primesIn_join_checked (a := 127589) (b := 127789) (c := 130021)
    (xs := segment47_2) (ys := primes47_3) (by decide) (by decide)
    segment47_2_eq primes47_3_eq

private def primes47_1 : List ℕ := segment47_1 ++ primes47_2

private theorem primes47_1_eq : primesIn 127389 130021 = primes47_1 := by
  unfold primes47_1
  exact primesIn_join_checked (a := 127389) (b := 127589) (c := 130021)
    (xs := segment47_1) (ys := primes47_2) (by decide) (by decide)
    segment47_1_eq primes47_2_eq

private def primes47_0 : List ℕ := segment47_0 ++ primes47_1

private theorem primes47_0_eq : primesIn 127189 130021 = primes47_0 := by
  unfold primes47_0
  exact primesIn_join_checked (a := 127189) (b := 127389) (c := 130021)
    (xs := segment47_0) (ys := primes47_1) (by decide) (by decide)
    segment47_0_eq primes47_1_eq

private def lengths47 : List ℕ := [1, 3, 3, 3, 4, 2, 1, 2, 2, 1, 2, 3, 1, 1, 2, 7, 9, 8, 1, 1, 3, 7, 3, 1, 2, 1, 1, 1, 2, 1, 3, 3, 1, 1, 4, 2, 1, 1, 2, 3, 4, 1, 3, 2, 2, 1, 6, 3, 2, 1, 3, 2, 7, 1, 2, 2, 2, 3, 2, 2, 1, 1, 12, 1, 1, 1, 1, 3, 4, 1, 3, 1, 3, 1, 5, 1, 2, 1, 1, 2, 1, 6, 9, 1, 4, 1, 4, 1, 1, 1, 2, 4, 2, 1, 1, 3, 2, 1, 4, 1]

theorem clusterBlock47 :
    VerifiedClusterBlock ⟨4500, 127189, some 127163⟩ ⟨4600, 130021, some 130003⟩ := by
  refine ⟨primes47_0, lengths47, primes47_0_eq, ?_, by decide +kernel⟩
  exact (encodedLengths_eq 4500 100 (by decide) (by decide +kernel)).trans (by decide +kernel)

private def segment48_0 : List ℕ := [130021, 130027, 130043, 130051, 130057, 130069, 130073, 130079, 130087, 130099, 130121, 130127, 130147, 130171, 130183, 130199, 130201, 130211]

private theorem segment48_0_eq : primesIn 130021 130221 = segment48_0 := by decide +kernel

private def segment48_1 : List ℕ := [130223, 130241, 130253, 130259, 130261, 130267, 130279, 130303, 130307, 130337, 130343, 130349, 130363, 130367, 130369, 130379, 130399, 130409, 130411]

private theorem segment48_1_eq : primesIn 130221 130421 = segment48_1 := by decide +kernel

private def segment48_2 : List ℕ := [130423, 130439, 130447, 130457, 130469, 130477, 130483, 130489, 130513, 130517, 130523, 130531, 130547, 130553, 130579, 130589, 130619]

private theorem segment48_2_eq : primesIn 130421 130621 = segment48_2 := by decide +kernel

private def segment48_3 : List ℕ := [130621, 130631, 130633, 130639, 130643, 130649, 130651, 130657, 130681, 130687, 130693, 130699, 130729, 130769, 130783, 130787, 130807, 130811, 130817]

private theorem segment48_3_eq : primesIn 130621 130821 = segment48_3 := by decide +kernel

private def segment48_4 : List ℕ := [130829, 130841, 130843, 130859, 130873, 130927, 130957, 130969, 130973, 130981, 130987, 131009, 131011]

private theorem segment48_4_eq : primesIn 130821 131021 = segment48_4 := by decide +kernel

private def segment48_5 : List ℕ := [131023, 131041, 131059, 131063, 131071, 131101, 131111, 131113, 131129, 131143, 131149, 131171, 131203, 131213]

private theorem segment48_5_eq : primesIn 131021 131221 = segment48_5 := by decide +kernel

private def segment48_6 : List ℕ := [131221, 131231, 131249, 131251, 131267, 131293, 131297, 131303, 131311, 131317, 131321, 131357, 131363, 131371, 131381, 131413]

private theorem segment48_6_eq : primesIn 131221 131421 = segment48_6 := by decide +kernel

private def segment48_7 : List ℕ := [131431, 131437, 131441, 131447, 131449, 131477, 131479, 131489, 131497, 131501, 131507, 131519, 131543, 131561, 131581, 131591, 131611, 131617]

private theorem segment48_7_eq : primesIn 131421 131621 = segment48_7 := by decide +kernel

private def segment48_8 : List ℕ := [131627, 131639, 131641, 131671, 131687, 131701, 131707, 131711, 131713, 131731, 131743, 131749, 131759, 131771, 131777, 131779, 131783, 131797]

private theorem segment48_8_eq : primesIn 131621 131821 = segment48_8 := by decide +kernel

private def segment48_9 : List ℕ := [131837, 131839, 131849, 131861, 131891, 131893, 131899, 131909, 131927, 131933, 131939, 131941, 131947, 131959, 131969, 132001, 132019]

private theorem segment48_9_eq : primesIn 131821 132021 = segment48_9 := by decide +kernel

private def segment48_10 : List ℕ := [132047, 132049, 132059, 132071, 132103, 132109, 132113, 132137, 132151, 132157, 132169, 132173, 132199]

private theorem segment48_10_eq : primesIn 132021 132221 = segment48_10 := by decide +kernel

private def segment48_11 : List ℕ := [132229, 132233, 132241, 132247, 132257, 132263, 132283, 132287, 132299, 132313, 132329, 132331, 132347, 132361, 132367, 132371, 132383, 132403, 132409]

private theorem segment48_11_eq : primesIn 132221 132421 = segment48_11 := by decide +kernel

private def segment48_12 : List ℕ := [132421, 132437, 132439, 132469, 132491, 132499, 132511, 132523, 132527, 132529, 132533, 132541, 132547, 132589, 132607, 132611, 132619]

private theorem segment48_12_eq : primesIn 132421 132621 = segment48_12 := by decide +kernel

private def segment48_13 : List ℕ := [132623, 132631, 132637, 132647, 132661, 132667, 132679, 132689, 132697, 132701, 132707, 132709, 132721, 132739, 132749, 132751, 132757, 132761, 132763]

private theorem segment48_13_eq : primesIn 132621 132817 = segment48_13 := by decide +kernel

private def primes48_13 : List ℕ := segment48_13

private theorem primes48_13_eq : primesIn 132621 132817 = primes48_13 :=
  segment48_13_eq

private def primes48_12 : List ℕ := segment48_12 ++ primes48_13

private theorem primes48_12_eq : primesIn 132421 132817 = primes48_12 := by
  unfold primes48_12
  exact primesIn_join_checked (a := 132421) (b := 132621) (c := 132817)
    (xs := segment48_12) (ys := primes48_13) (by decide) (by decide)
    segment48_12_eq primes48_13_eq

private def primes48_11 : List ℕ := segment48_11 ++ primes48_12

private theorem primes48_11_eq : primesIn 132221 132817 = primes48_11 := by
  unfold primes48_11
  exact primesIn_join_checked (a := 132221) (b := 132421) (c := 132817)
    (xs := segment48_11) (ys := primes48_12) (by decide) (by decide)
    segment48_11_eq primes48_12_eq

private def primes48_10 : List ℕ := segment48_10 ++ primes48_11

private theorem primes48_10_eq : primesIn 132021 132817 = primes48_10 := by
  unfold primes48_10
  exact primesIn_join_checked (a := 132021) (b := 132221) (c := 132817)
    (xs := segment48_10) (ys := primes48_11) (by decide) (by decide)
    segment48_10_eq primes48_11_eq

private def primes48_9 : List ℕ := segment48_9 ++ primes48_10

private theorem primes48_9_eq : primesIn 131821 132817 = primes48_9 := by
  unfold primes48_9
  exact primesIn_join_checked (a := 131821) (b := 132021) (c := 132817)
    (xs := segment48_9) (ys := primes48_10) (by decide) (by decide)
    segment48_9_eq primes48_10_eq

private def primes48_8 : List ℕ := segment48_8 ++ primes48_9

private theorem primes48_8_eq : primesIn 131621 132817 = primes48_8 := by
  unfold primes48_8
  exact primesIn_join_checked (a := 131621) (b := 131821) (c := 132817)
    (xs := segment48_8) (ys := primes48_9) (by decide) (by decide)
    segment48_8_eq primes48_9_eq

private def primes48_7 : List ℕ := segment48_7 ++ primes48_8

private theorem primes48_7_eq : primesIn 131421 132817 = primes48_7 := by
  unfold primes48_7
  exact primesIn_join_checked (a := 131421) (b := 131621) (c := 132817)
    (xs := segment48_7) (ys := primes48_8) (by decide) (by decide)
    segment48_7_eq primes48_8_eq

private def primes48_6 : List ℕ := segment48_6 ++ primes48_7

private theorem primes48_6_eq : primesIn 131221 132817 = primes48_6 := by
  unfold primes48_6
  exact primesIn_join_checked (a := 131221) (b := 131421) (c := 132817)
    (xs := segment48_6) (ys := primes48_7) (by decide) (by decide)
    segment48_6_eq primes48_7_eq

private def primes48_5 : List ℕ := segment48_5 ++ primes48_6

private theorem primes48_5_eq : primesIn 131021 132817 = primes48_5 := by
  unfold primes48_5
  exact primesIn_join_checked (a := 131021) (b := 131221) (c := 132817)
    (xs := segment48_5) (ys := primes48_6) (by decide) (by decide)
    segment48_5_eq primes48_6_eq

private def primes48_4 : List ℕ := segment48_4 ++ primes48_5

private theorem primes48_4_eq : primesIn 130821 132817 = primes48_4 := by
  unfold primes48_4
  exact primesIn_join_checked (a := 130821) (b := 131021) (c := 132817)
    (xs := segment48_4) (ys := primes48_5) (by decide) (by decide)
    segment48_4_eq primes48_5_eq

private def primes48_3 : List ℕ := segment48_3 ++ primes48_4

private theorem primes48_3_eq : primesIn 130621 132817 = primes48_3 := by
  unfold primes48_3
  exact primesIn_join_checked (a := 130621) (b := 130821) (c := 132817)
    (xs := segment48_3) (ys := primes48_4) (by decide) (by decide)
    segment48_3_eq primes48_4_eq

private def primes48_2 : List ℕ := segment48_2 ++ primes48_3

private theorem primes48_2_eq : primesIn 130421 132817 = primes48_2 := by
  unfold primes48_2
  exact primesIn_join_checked (a := 130421) (b := 130621) (c := 132817)
    (xs := segment48_2) (ys := primes48_3) (by decide) (by decide)
    segment48_2_eq primes48_3_eq

private def primes48_1 : List ℕ := segment48_1 ++ primes48_2

private theorem primes48_1_eq : primesIn 130221 132817 = primes48_1 := by
  unfold primes48_1
  exact primesIn_join_checked (a := 130221) (b := 130421) (c := 132817)
    (xs := segment48_1) (ys := primes48_2) (by decide) (by decide)
    segment48_1_eq primes48_2_eq

private def primes48_0 : List ℕ := segment48_0 ++ primes48_1

private theorem primes48_0_eq : primesIn 130021 132817 = primes48_0 := by
  unfold primes48_0
  exact primesIn_join_checked (a := 130021) (b := 130221) (c := 132817)
    (xs := segment48_0) (ys := primes48_1) (by decide) (by decide)
    segment48_0_eq primes48_1_eq

private def lengths48 : List ℕ := [2, 3, 4, 1, 2, 1, 1, 1, 3, 1, 1, 4, 1, 2, 3, 4, 3, 1, 3, 4, 4, 2, 2, 9, 4, 1, 1, 2, 3, 1, 2, 1, 1, 1, 1, 4, 2, 1, 1, 3, 3, 1, 2, 1, 4, 2, 1, 6, 4, 1, 5, 6, 1, 1, 1, 2, 3, 2, 1, 1, 4, 1, 3, 4, 1, 3, 1, 4, 5, 2, 1, 1, 3, 1, 3, 1, 2, 2, 1, 6, 2, 1, 1, 2, 1, 3, 1, 2, 1, 2, 1, 2, 1, 6, 1, 7, 2, 6, 1, 6]

theorem clusterBlock48 :
    VerifiedClusterBlock ⟨4600, 130021, some 130003⟩ ⟨4700, 132817, some 132763⟩ := by
  refine ⟨primes48_0, lengths48, primes48_0_eq, ?_, by decide +kernel⟩
  exact (encodedLengths_eq 4600 100 (by decide) (by decide +kernel)).trans (by decide +kernel)

private def segment49_0 : List ℕ := [132817, 132833, 132851, 132857, 132859, 132863, 132887, 132893, 132911, 132929, 132947, 132949, 132953, 132961, 132967, 132971, 132989, 133013]

private theorem segment49_0_eq : primesIn 132817 133017 = segment49_0 := by decide +kernel

private def segment49_1 : List ℕ := [133033, 133039, 133051, 133069, 133073, 133087, 133097, 133103, 133109, 133117, 133121, 133153, 133157, 133169, 133183, 133187, 133201, 133213]

private theorem segment49_1_eq : primesIn 133017 133217 = segment49_1 := by decide +kernel

private def segment49_2 : List ℕ := [133241, 133253, 133261, 133271, 133277, 133279, 133283, 133303, 133319, 133321, 133327, 133337, 133349, 133351, 133379, 133387, 133391, 133403]

private theorem segment49_2_eq : primesIn 133217 133417 = segment49_2 := by decide +kernel

private def segment49_3 : List ℕ := [133417, 133439, 133447, 133451, 133481, 133493, 133499, 133519, 133541, 133543, 133559, 133571, 133583, 133597]

private theorem segment49_3_eq : primesIn 133417 133617 = segment49_3 := by decide +kernel

private def segment49_4 : List ℕ := [133631, 133633, 133649, 133657, 133669, 133673, 133691, 133697, 133709, 133711, 133717, 133723, 133733, 133769, 133781, 133801, 133811, 133813]

private theorem segment49_4_eq : primesIn 133617 133817 = segment49_4 := by decide +kernel

private def segment49_5 : List ℕ := [133831, 133843, 133853, 133873, 133877, 133919, 133949, 133963, 133967, 133979, 133981, 133993, 133999]

private theorem segment49_5_eq : primesIn 133817 134017 = segment49_5 := by decide +kernel

private def segment49_6 : List ℕ := [134033, 134039, 134047, 134053, 134059, 134077, 134081, 134087, 134089, 134093, 134129, 134153, 134161, 134171, 134177, 134191, 134207, 134213]

private theorem segment49_6_eq : primesIn 134017 134217 = segment49_6 := by decide +kernel

private def segment49_7 : List ℕ := [134219, 134227, 134243, 134257, 134263, 134269, 134287, 134291, 134293, 134327, 134333, 134339, 134341, 134353, 134359, 134363, 134369, 134371, 134399, 134401]

private theorem segment49_7_eq : primesIn 134217 134417 = segment49_7 := by decide +kernel

private def segment49_8 : List ℕ := [134417, 134437, 134443, 134471, 134489, 134503, 134507, 134513, 134581, 134587, 134591, 134593, 134597, 134609]

private theorem segment49_8_eq : primesIn 134417 134617 = segment49_8 := by decide +kernel

private def segment49_9 : List ℕ := [134639, 134669, 134677, 134681, 134683, 134699, 134707, 134731, 134741, 134753, 134777, 134789, 134807]

private theorem segment49_9_eq : primesIn 134617 134817 = segment49_9 := by decide +kernel

private def segment49_10 : List ℕ := [134837, 134839, 134851, 134857, 134867, 134873, 134887, 134909, 134917, 134921, 134923, 134947, 134951, 134989, 134999, 135007]

private theorem segment49_10_eq : primesIn 134817 135017 = segment49_10 := by decide +kernel

private def segment49_11 : List ℕ := [135017, 135019, 135029, 135043, 135049, 135059, 135077, 135089, 135101, 135119, 135131, 135151, 135173, 135181, 135193, 135197, 135209, 135211]

private theorem segment49_11_eq : primesIn 135017 135217 = segment49_11 := by decide +kernel

private def segment49_12 : List ℕ := [135221, 135241, 135257, 135271, 135277, 135281, 135283, 135301, 135319, 135329, 135347, 135349, 135353]

private theorem segment49_12_eq : primesIn 135217 135367 = segment49_12 := by decide +kernel

private def primes49_12 : List ℕ := segment49_12

private theorem primes49_12_eq : primesIn 135217 135367 = primes49_12 :=
  segment49_12_eq

private def primes49_11 : List ℕ := segment49_11 ++ primes49_12

private theorem primes49_11_eq : primesIn 135017 135367 = primes49_11 := by
  unfold primes49_11
  exact primesIn_join_checked (a := 135017) (b := 135217) (c := 135367)
    (xs := segment49_11) (ys := primes49_12) (by decide) (by decide)
    segment49_11_eq primes49_12_eq

private def primes49_10 : List ℕ := segment49_10 ++ primes49_11

private theorem primes49_10_eq : primesIn 134817 135367 = primes49_10 := by
  unfold primes49_10
  exact primesIn_join_checked (a := 134817) (b := 135017) (c := 135367)
    (xs := segment49_10) (ys := primes49_11) (by decide) (by decide)
    segment49_10_eq primes49_11_eq

private def primes49_9 : List ℕ := segment49_9 ++ primes49_10

private theorem primes49_9_eq : primesIn 134617 135367 = primes49_9 := by
  unfold primes49_9
  exact primesIn_join_checked (a := 134617) (b := 134817) (c := 135367)
    (xs := segment49_9) (ys := primes49_10) (by decide) (by decide)
    segment49_9_eq primes49_10_eq

private def primes49_8 : List ℕ := segment49_8 ++ primes49_9

private theorem primes49_8_eq : primesIn 134417 135367 = primes49_8 := by
  unfold primes49_8
  exact primesIn_join_checked (a := 134417) (b := 134617) (c := 135367)
    (xs := segment49_8) (ys := primes49_9) (by decide) (by decide)
    segment49_8_eq primes49_9_eq

private def primes49_7 : List ℕ := segment49_7 ++ primes49_8

private theorem primes49_7_eq : primesIn 134217 135367 = primes49_7 := by
  unfold primes49_7
  exact primesIn_join_checked (a := 134217) (b := 134417) (c := 135367)
    (xs := segment49_7) (ys := primes49_8) (by decide) (by decide)
    segment49_7_eq primes49_8_eq

private def primes49_6 : List ℕ := segment49_6 ++ primes49_7

private theorem primes49_6_eq : primesIn 134017 135367 = primes49_6 := by
  unfold primes49_6
  exact primesIn_join_checked (a := 134017) (b := 134217) (c := 135367)
    (xs := segment49_6) (ys := primes49_7) (by decide) (by decide)
    segment49_6_eq primes49_7_eq

private def primes49_5 : List ℕ := segment49_5 ++ primes49_6

private theorem primes49_5_eq : primesIn 133817 135367 = primes49_5 := by
  unfold primes49_5
  exact primesIn_join_checked (a := 133817) (b := 134017) (c := 135367)
    (xs := segment49_5) (ys := primes49_6) (by decide) (by decide)
    segment49_5_eq primes49_6_eq

private def primes49_4 : List ℕ := segment49_4 ++ primes49_5

private theorem primes49_4_eq : primesIn 133617 135367 = primes49_4 := by
  unfold primes49_4
  exact primesIn_join_checked (a := 133617) (b := 133817) (c := 135367)
    (xs := segment49_4) (ys := primes49_5) (by decide) (by decide)
    segment49_4_eq primes49_5_eq

private def primes49_3 : List ℕ := segment49_3 ++ primes49_4

private theorem primes49_3_eq : primesIn 133417 135367 = primes49_3 := by
  unfold primes49_3
  exact primesIn_join_checked (a := 133417) (b := 133617) (c := 135367)
    (xs := segment49_3) (ys := primes49_4) (by decide) (by decide)
    segment49_3_eq primes49_4_eq

private def primes49_2 : List ℕ := segment49_2 ++ primes49_3

private theorem primes49_2_eq : primesIn 133217 135367 = primes49_2 := by
  unfold primes49_2
  exact primesIn_join_checked (a := 133217) (b := 133417) (c := 135367)
    (xs := segment49_2) (ys := primes49_3) (by decide) (by decide)
    segment49_2_eq primes49_3_eq

private def primes49_1 : List ℕ := segment49_1 ++ primes49_2

private theorem primes49_1_eq : primesIn 133017 135367 = primes49_1 := by
  unfold primes49_1
  exact primesIn_join_checked (a := 133017) (b := 133217) (c := 135367)
    (xs := segment49_1) (ys := primes49_2) (by decide) (by decide)
    segment49_1_eq primes49_2_eq

private def primes49_0 : List ℕ := segment49_0 ++ primes49_1

private theorem primes49_0_eq : primesIn 132817 135367 = primes49_0 := by
  unfold primes49_0
  exact primesIn_join_checked (a := 132817) (b := 133017) (c := 135367)
    (xs := segment49_0) (ys := primes49_1) (by decide) (by decide)
    segment49_0_eq primes49_1_eq

private def lengths49 : List ℕ := [1, 1, 4, 2, 1, 1, 6, 1, 1, 2, 1, 2, 6, 2, 1, 2, 1, 1, 1, 6, 1, 4, 2, 3, 1, 1, 3, 1, 2, 1, 2, 1, 1, 1, 1, 2, 2, 2, 2, 5, 1, 1, 3, 1, 2, 2, 1, 1, 2, 2, 2, 5, 5, 1, 4, 1, 4, 1, 3, 3, 4, 5, 2, 1, 2, 1, 1, 3, 5, 1, 1, 4, 2, 2, 1, 1, 1, 1, 2, 4, 1, 4, 2, 6, 3, 1, 1, 1, 1, 1, 1, 2, 2, 3, 1, 1, 4, 1, 2, 3]

theorem clusterBlock49 :
    VerifiedClusterBlock ⟨4700, 132817, some 132763⟩ ⟨4800, 135367, some 135353⟩ := by
  refine ⟨primes49_0, lengths49, primes49_0_eq, ?_, by decide +kernel⟩
  exact (encodedLengths_eq 4700 100 (by decide) (by decide +kernel)).trans (by decide +kernel)
