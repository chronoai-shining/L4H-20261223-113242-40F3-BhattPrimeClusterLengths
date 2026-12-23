import Blocks

private def segment40_0 : List ℕ := [107563, 107581, 107599, 107603, 107609, 107621, 107641, 107647, 107671, 107687, 107693, 107699, 107713, 107717, 107719, 107741, 107747, 107761]

private theorem segment40_0_eq : primesIn 107563 107763 = segment40_0 := by decide +kernel

private def segment40_1 : List ℕ := [107773, 107777, 107791, 107827, 107837, 107839, 107843, 107857, 107867, 107873, 107881, 107897, 107903, 107923, 107927, 107941, 107951]

private theorem segment40_1_eq : primesIn 107763 107963 = segment40_1 := by decide +kernel

private def segment40_2 : List ℕ := [107971, 107981, 107999, 108007, 108011, 108013, 108023, 108037, 108041, 108061, 108079, 108089, 108107, 108109, 108127, 108131, 108139, 108161]

private theorem segment40_2_eq : primesIn 107963 108163 = segment40_2 := by decide +kernel

private def segment40_3 : List ℕ := [108179, 108187, 108191, 108193, 108203, 108211, 108217, 108223, 108233, 108247, 108263, 108271, 108287, 108289, 108293, 108301, 108343, 108347, 108359]

private theorem segment40_3_eq : primesIn 108163 108363 = segment40_3 := by decide +kernel

private def segment40_4 : List ℕ := [108377, 108379, 108401, 108413, 108421, 108439, 108457, 108461, 108463, 108497, 108499, 108503, 108517, 108529, 108533, 108541, 108553, 108557]

private theorem segment40_4_eq : primesIn 108363 108563 = segment40_4 := by decide +kernel

private def segment40_5 : List ℕ := [108571, 108587, 108631, 108637, 108643, 108649, 108677, 108707, 108709, 108727, 108739, 108751, 108761]

private theorem segment40_5_eq : primesIn 108563 108763 = segment40_5 := by decide +kernel

private def segment40_6 : List ℕ := [108769, 108791, 108793, 108799, 108803, 108821, 108827, 108863, 108869, 108877, 108881, 108883, 108887, 108893, 108907, 108917, 108923, 108929, 108943, 108947, 108949, 108959, 108961]

private theorem segment40_6_eq : primesIn 108763 108963 = segment40_6 := by decide +kernel

private def segment40_7 : List ℕ := [108967, 108971, 108991, 109001, 109013, 109037, 109049, 109063, 109073, 109097, 109103, 109111, 109121, 109133, 109139, 109141, 109147, 109159]

private theorem segment40_7_eq : primesIn 108963 109163 = segment40_7 := by decide +kernel

private def segment40_8 : List ℕ := [109169, 109171, 109199, 109201, 109211, 109229, 109253, 109267, 109279, 109297, 109303, 109313, 109321, 109331, 109357]

private theorem segment40_8_eq : primesIn 109163 109363 = segment40_8 := by decide +kernel

private def segment40_9 : List ℕ := [109363, 109367, 109379, 109387, 109391, 109397, 109423, 109433, 109441, 109451, 109453, 109469, 109471, 109481, 109507, 109517, 109519, 109537, 109541, 109547]

private theorem segment40_9_eq : primesIn 109363 109563 = segment40_9 := by decide +kernel

private def segment40_10 : List ℕ := [109567, 109579, 109583, 109589, 109597, 109609, 109619, 109621, 109639, 109661, 109663, 109673, 109717, 109721, 109741, 109751]

private theorem segment40_10_eq : primesIn 109563 109763 = segment40_10 := by decide +kernel

private def segment40_11 : List ℕ := [109789, 109793, 109807, 109819, 109829, 109831, 109841, 109843, 109847, 109849, 109859, 109873, 109883, 109891, 109897, 109903, 109913, 109919, 109937, 109943, 109961]

private theorem segment40_11_eq : primesIn 109763 109963 = segment40_11 := by decide +kernel

private def segment40_12 : List ℕ := [109987, 110017, 110023, 110039, 110051, 110059, 110063, 110069, 110083, 110119, 110129, 110161]

private theorem segment40_12_eq : primesIn 109963 110163 = segment40_12 := by decide +kernel

private def segment40_13 : List ℕ := [110183, 110221, 110233, 110237, 110251, 110261, 110269, 110273, 110281, 110291, 110311, 110321, 110323, 110339, 110359]

private theorem segment40_13_eq : primesIn 110163 110363 = segment40_13 := by decide +kernel

private def segment40_14 : List ℕ := []

private theorem segment40_14_eq : primesIn 110363 110419 = segment40_14 := by decide +kernel

private def primes40_14 : List ℕ := segment40_14

private theorem primes40_14_eq : primesIn 110363 110419 = primes40_14 :=
  segment40_14_eq

private def primes40_13 : List ℕ := segment40_13 ++ primes40_14

private theorem primes40_13_eq : primesIn 110163 110419 = primes40_13 := by
  unfold primes40_13
  exact primesIn_join_checked (a := 110163) (b := 110363) (c := 110419)
    (xs := segment40_13) (ys := primes40_14) (by decide) (by decide)
    segment40_13_eq primes40_14_eq

private def primes40_12 : List ℕ := segment40_12 ++ primes40_13

private theorem primes40_12_eq : primesIn 109963 110419 = primes40_12 := by
  unfold primes40_12
  exact primesIn_join_checked (a := 109963) (b := 110163) (c := 110419)
    (xs := segment40_12) (ys := primes40_13) (by decide) (by decide)
    segment40_12_eq primes40_13_eq

private def primes40_11 : List ℕ := segment40_11 ++ primes40_12

private theorem primes40_11_eq : primesIn 109763 110419 = primes40_11 := by
  unfold primes40_11
  exact primesIn_join_checked (a := 109763) (b := 109963) (c := 110419)
    (xs := segment40_11) (ys := primes40_12) (by decide) (by decide)
    segment40_11_eq primes40_12_eq

private def primes40_10 : List ℕ := segment40_10 ++ primes40_11

private theorem primes40_10_eq : primesIn 109563 110419 = primes40_10 := by
  unfold primes40_10
  exact primesIn_join_checked (a := 109563) (b := 109763) (c := 110419)
    (xs := segment40_10) (ys := primes40_11) (by decide) (by decide)
    segment40_10_eq primes40_11_eq

private def primes40_9 : List ℕ := segment40_9 ++ primes40_10

private theorem primes40_9_eq : primesIn 109363 110419 = primes40_9 := by
  unfold primes40_9
  exact primesIn_join_checked (a := 109363) (b := 109563) (c := 110419)
    (xs := segment40_9) (ys := primes40_10) (by decide) (by decide)
    segment40_9_eq primes40_10_eq

private def primes40_8 : List ℕ := segment40_8 ++ primes40_9

private theorem primes40_8_eq : primesIn 109163 110419 = primes40_8 := by
  unfold primes40_8
  exact primesIn_join_checked (a := 109163) (b := 109363) (c := 110419)
    (xs := segment40_8) (ys := primes40_9) (by decide) (by decide)
    segment40_8_eq primes40_9_eq

private def primes40_7 : List ℕ := segment40_7 ++ primes40_8

private theorem primes40_7_eq : primesIn 108963 110419 = primes40_7 := by
  unfold primes40_7
  exact primesIn_join_checked (a := 108963) (b := 109163) (c := 110419)
    (xs := segment40_7) (ys := primes40_8) (by decide) (by decide)
    segment40_7_eq primes40_8_eq

private def primes40_6 : List ℕ := segment40_6 ++ primes40_7

private theorem primes40_6_eq : primesIn 108763 110419 = primes40_6 := by
  unfold primes40_6
  exact primesIn_join_checked (a := 108763) (b := 108963) (c := 110419)
    (xs := segment40_6) (ys := primes40_7) (by decide) (by decide)
    segment40_6_eq primes40_7_eq

private def primes40_5 : List ℕ := segment40_5 ++ primes40_6

private theorem primes40_5_eq : primesIn 108563 110419 = primes40_5 := by
  unfold primes40_5
  exact primesIn_join_checked (a := 108563) (b := 108763) (c := 110419)
    (xs := segment40_5) (ys := primes40_6) (by decide) (by decide)
    segment40_5_eq primes40_6_eq

private def primes40_4 : List ℕ := segment40_4 ++ primes40_5

private theorem primes40_4_eq : primesIn 108363 110419 = primes40_4 := by
  unfold primes40_4
  exact primesIn_join_checked (a := 108363) (b := 108563) (c := 110419)
    (xs := segment40_4) (ys := primes40_5) (by decide) (by decide)
    segment40_4_eq primes40_5_eq

private def primes40_3 : List ℕ := segment40_3 ++ primes40_4

private theorem primes40_3_eq : primesIn 108163 110419 = primes40_3 := by
  unfold primes40_3
  exact primesIn_join_checked (a := 108163) (b := 108363) (c := 110419)
    (xs := segment40_3) (ys := primes40_4) (by decide) (by decide)
    segment40_3_eq primes40_4_eq

private def primes40_2 : List ℕ := segment40_2 ++ primes40_3

private theorem primes40_2_eq : primesIn 107963 110419 = primes40_2 := by
  unfold primes40_2
  exact primesIn_join_checked (a := 107963) (b := 108163) (c := 110419)
    (xs := segment40_2) (ys := primes40_3) (by decide) (by decide)
    segment40_2_eq primes40_3_eq

private def primes40_1 : List ℕ := segment40_1 ++ primes40_2

private theorem primes40_1_eq : primesIn 107763 110419 = primes40_1 := by
  unfold primes40_1
  exact primesIn_join_checked (a := 107763) (b := 107963) (c := 110419)
    (xs := segment40_1) (ys := primes40_2) (by decide) (by decide)
    segment40_1_eq primes40_2_eq

private def primes40_0 : List ℕ := segment40_0 ++ primes40_1

private theorem primes40_0_eq : primesIn 107563 110419 = primes40_0 := by
  unfold primes40_0
  exact primesIn_join_checked (a := 107563) (b := 107763) (c := 110419)
    (xs := segment40_0) (ys := primes40_1) (by decide) (by decide)
    segment40_0_eq primes40_1_eq

private def lengths40 : List ℕ := [1, 1, 3, 1, 2, 1, 3, 3, 2, 1, 2, 1, 4, 4, 2, 2, 2, 2, 5, 2, 1, 2, 2, 3, 1, 9, 1, 2, 4, 2, 1, 2, 1, 2, 1, 3, 3, 1, 3, 2, 1, 1, 4, 1, 2, 1, 1, 3, 4, 2, 7, 4, 7, 2, 1, 1, 1, 2, 4, 4, 3, 3, 1, 1, 1, 1, 5, 3, 4, 5, 3, 3, 3, 1, 4, 3, 1, 3, 2, 2, 2, 1, 8, 7, 2, 1, 1, 2, 1, 4, 1, 2, 1, 1, 1, 2, 6, 3, 1, 1]

theorem clusterBlock40 :
    VerifiedClusterBlock ⟨3800, 107563, some 107509⟩ ⟨3900, 110419, some 110359⟩ := by
  refine ⟨primes40_0, lengths40, primes40_0_eq, ?_, by decide +kernel⟩
  exact (encodedLengths_eq 3800 100 (by decide) (by decide +kernel)).trans (by decide +kernel)

private def segment41_0 : List ℕ := [110419, 110431, 110437, 110441, 110459, 110477, 110479, 110491, 110501, 110503, 110527, 110533, 110543, 110557, 110563, 110567, 110569, 110573, 110581, 110587, 110597, 110603, 110609]

private theorem segment41_0_eq : primesIn 110419 110619 = segment41_0 := by decide +kernel

private def segment41_1 : List ℕ := [110623, 110629, 110641, 110647, 110651, 110681, 110711, 110729, 110731, 110749, 110753, 110771, 110777, 110807, 110813]

private theorem segment41_1_eq : primesIn 110619 110819 = segment41_1 := by decide +kernel

private def segment41_2 : List ℕ := [110819, 110821, 110849, 110863, 110879, 110881, 110899, 110909, 110917, 110921, 110923, 110927, 110933, 110939, 110947, 110951, 110969, 110977, 110989]

private theorem segment41_2_eq : primesIn 110819 111019 = segment41_2 := by decide +kernel

private def segment41_3 : List ℕ := [111029, 111031, 111043, 111049, 111053, 111091, 111103, 111109, 111119, 111121, 111127, 111143, 111149, 111187, 111191, 111211, 111217]

private theorem segment41_3_eq : primesIn 111019 111219 = segment41_3 := by decide +kernel

private def segment41_4 : List ℕ := [111227, 111229, 111253, 111263, 111269, 111271, 111301, 111317, 111323, 111337, 111341, 111347, 111373, 111409]

private theorem segment41_4_eq : primesIn 111219 111419 = segment41_4 := by decide +kernel

private def segment41_5 : List ℕ := [111427, 111431, 111439, 111443, 111467, 111487, 111491, 111493, 111497, 111509, 111521, 111533, 111539, 111577, 111581, 111593, 111599, 111611]

private theorem segment41_5_eq : primesIn 111419 111619 = segment41_5 := by decide +kernel

private def segment41_6 : List ℕ := [111623, 111637, 111641, 111653, 111659, 111667, 111697, 111721, 111731, 111733, 111751, 111767, 111773, 111779, 111781, 111791, 111799]

private theorem segment41_6_eq : primesIn 111619 111819 = segment41_6 := by decide +kernel

private def segment41_7 : List ℕ := [111821, 111827, 111829, 111833, 111847, 111857, 111863, 111869, 111871, 111893, 111913, 111919, 111949, 111953, 111959, 111973, 111977, 111997]

private theorem segment41_7_eq : primesIn 111819 112019 = segment41_7 := by decide +kernel

private def segment41_8 : List ℕ := [112019, 112031, 112061, 112067, 112069, 112087, 112097, 112103, 112111, 112121, 112129, 112139, 112153, 112163, 112181, 112199, 112207, 112213]

private theorem segment41_8_eq : primesIn 112019 112219 = segment41_8 := by decide +kernel

private def segment41_9 : List ℕ := [112223, 112237, 112241, 112247, 112249, 112253, 112261, 112279, 112289, 112291, 112297, 112303, 112327, 112331, 112337, 112339, 112349, 112361, 112363, 112397, 112403]

private theorem segment41_9_eq : primesIn 112219 112419 = segment41_9 := by decide +kernel

private def segment41_10 : List ℕ := [112429, 112459, 112481, 112501, 112507, 112543, 112559, 112571, 112573, 112577, 112583, 112589, 112601, 112603]

private theorem segment41_10_eq : primesIn 112419 112619 = segment41_10 := by decide +kernel

private def segment41_11 : List ℕ := [112621, 112643, 112657, 112663, 112687, 112691, 112741, 112757, 112759, 112771, 112787, 112799, 112807]

private theorem segment41_11_eq : primesIn 112619 112819 = segment41_11 := by decide +kernel

private def segment41_12 : List ℕ := [112831, 112843, 112859, 112877, 112901, 112909, 112913, 112919, 112921, 112927, 112939, 112951, 112967, 112979, 112997, 113011, 113017]

private theorem segment41_12_eq : primesIn 112819 113019 = segment41_12 := by decide +kernel

private def segment41_13 : List ℕ := [113021, 113023, 113027, 113039, 113041, 113051, 113063, 113081, 113083, 113089, 113093]

private theorem segment41_13_eq : primesIn 113019 113111 = segment41_13 := by decide +kernel

private def primes41_13 : List ℕ := segment41_13

private theorem primes41_13_eq : primesIn 113019 113111 = primes41_13 :=
  segment41_13_eq

private def primes41_12 : List ℕ := segment41_12 ++ primes41_13

private theorem primes41_12_eq : primesIn 112819 113111 = primes41_12 := by
  unfold primes41_12
  exact primesIn_join_checked (a := 112819) (b := 113019) (c := 113111)
    (xs := segment41_12) (ys := primes41_13) (by decide) (by decide)
    segment41_12_eq primes41_13_eq

private def primes41_11 : List ℕ := segment41_11 ++ primes41_12

private theorem primes41_11_eq : primesIn 112619 113111 = primes41_11 := by
  unfold primes41_11
  exact primesIn_join_checked (a := 112619) (b := 112819) (c := 113111)
    (xs := segment41_11) (ys := primes41_12) (by decide) (by decide)
    segment41_11_eq primes41_12_eq

private def primes41_10 : List ℕ := segment41_10 ++ primes41_11

private theorem primes41_10_eq : primesIn 112419 113111 = primes41_10 := by
  unfold primes41_10
  exact primesIn_join_checked (a := 112419) (b := 112619) (c := 113111)
    (xs := segment41_10) (ys := primes41_11) (by decide) (by decide)
    segment41_10_eq primes41_11_eq

private def primes41_9 : List ℕ := segment41_9 ++ primes41_10

private theorem primes41_9_eq : primesIn 112219 113111 = primes41_9 := by
  unfold primes41_9
  exact primesIn_join_checked (a := 112219) (b := 112419) (c := 113111)
    (xs := segment41_9) (ys := primes41_10) (by decide) (by decide)
    segment41_9_eq primes41_10_eq

private def primes41_8 : List ℕ := segment41_8 ++ primes41_9

private theorem primes41_8_eq : primesIn 112019 113111 = primes41_8 := by
  unfold primes41_8
  exact primesIn_join_checked (a := 112019) (b := 112219) (c := 113111)
    (xs := segment41_8) (ys := primes41_9) (by decide) (by decide)
    segment41_8_eq primes41_9_eq

private def primes41_7 : List ℕ := segment41_7 ++ primes41_8

private theorem primes41_7_eq : primesIn 111819 113111 = primes41_7 := by
  unfold primes41_7
  exact primesIn_join_checked (a := 111819) (b := 112019) (c := 113111)
    (xs := segment41_7) (ys := primes41_8) (by decide) (by decide)
    segment41_7_eq primes41_8_eq

private def primes41_6 : List ℕ := segment41_6 ++ primes41_7

private theorem primes41_6_eq : primesIn 111619 113111 = primes41_6 := by
  unfold primes41_6
  exact primesIn_join_checked (a := 111619) (b := 111819) (c := 113111)
    (xs := segment41_6) (ys := primes41_7) (by decide) (by decide)
    segment41_6_eq primes41_7_eq

private def primes41_5 : List ℕ := segment41_5 ++ primes41_6

private theorem primes41_5_eq : primesIn 111419 113111 = primes41_5 := by
  unfold primes41_5
  exact primesIn_join_checked (a := 111419) (b := 111619) (c := 113111)
    (xs := segment41_5) (ys := primes41_6) (by decide) (by decide)
    segment41_5_eq primes41_6_eq

private def primes41_4 : List ℕ := segment41_4 ++ primes41_5

private theorem primes41_4_eq : primesIn 111219 113111 = primes41_4 := by
  unfold primes41_4
  exact primesIn_join_checked (a := 111219) (b := 111419) (c := 113111)
    (xs := segment41_4) (ys := primes41_5) (by decide) (by decide)
    segment41_4_eq primes41_5_eq

private def primes41_3 : List ℕ := segment41_3 ++ primes41_4

private theorem primes41_3_eq : primesIn 111019 113111 = primes41_3 := by
  unfold primes41_3
  exact primesIn_join_checked (a := 111019) (b := 111219) (c := 113111)
    (xs := segment41_3) (ys := primes41_4) (by decide) (by decide)
    segment41_3_eq primes41_4_eq

private def primes41_2 : List ℕ := segment41_2 ++ primes41_3

private theorem primes41_2_eq : primesIn 110819 113111 = primes41_2 := by
  unfold primes41_2
  exact primesIn_join_checked (a := 110819) (b := 111019) (c := 113111)
    (xs := segment41_2) (ys := primes41_3) (by decide) (by decide)
    segment41_2_eq primes41_3_eq

private def primes41_1 : List ℕ := segment41_1 ++ primes41_2

private theorem primes41_1_eq : primesIn 110619 113111 = primes41_1 := by
  unfold primes41_1
  exact primesIn_join_checked (a := 110619) (b := 110819) (c := 113111)
    (xs := segment41_1) (ys := primes41_2) (by decide) (by decide)
    segment41_1_eq primes41_2_eq

private def primes41_0 : List ℕ := segment41_0 ++ primes41_1

private theorem primes41_0_eq : primesIn 110419 113111 = primes41_0 := by
  unfold primes41_0
  exact primesIn_join_checked (a := 110419) (b := 110619) (c := 113111)
    (xs := segment41_0) (ys := primes41_1) (by decide) (by decide)
    segment41_0_eq primes41_1_eq

private def lengths41 : List ℕ := [1, 3, 1, 2, 3, 3, 10, 2, 3, 1, 1, 2, 2, 2, 4, 1, 1, 2, 10, 2, 1, 2, 3, 1, 5, 2, 2, 4, 4, 1, 2, 3, 1, 1, 4, 1, 4, 1, 1, 2, 2, 2, 1, 1, 2, 3, 1, 3, 1, 6, 4, 5, 1, 2, 3, 2, 1, 1, 1, 3, 7, 2, 1, 4, 6, 5, 5, 2, 2, 1, 1, 1, 2, 1, 1, 5, 2, 1, 1, 2, 2, 1, 2, 1, 1, 2, 1, 1, 1, 1, 6, 1, 1, 1, 1, 1, 5, 3, 1, 4]

theorem clusterBlock41 :
    VerifiedClusterBlock ⟨3900, 110419, some 110359⟩ ⟨4000, 113111, some 113093⟩ := by
  refine ⟨primes41_0, lengths41, primes41_0_eq, ?_, by decide +kernel⟩
  exact (encodedLengths_eq 3900 100 (by decide) (by decide +kernel)).trans (by decide +kernel)

private def segment42_0 : List ℕ := [113111, 113117, 113123, 113131, 113143, 113147, 113149, 113153, 113159, 113161, 113167, 113171, 113173, 113177, 113189, 113209, 113213, 113227, 113233, 113279, 113287]

private theorem segment42_0_eq : primesIn 113111 113311 = segment42_0 := by decide +kernel

private def segment42_1 : List ℕ := [113327, 113329, 113341, 113357, 113359, 113363, 113371, 113381, 113383, 113417, 113437, 113453, 113467, 113489, 113497, 113501]

private theorem segment42_1_eq : primesIn 113311 113511 = segment42_1 := by decide +kernel

private def segment42_2 : List ℕ := [113513, 113537, 113539, 113557, 113567, 113591, 113621, 113623, 113647, 113657, 113683]

private theorem segment42_2_eq : primesIn 113511 113711 = segment42_2 := by decide +kernel

private def segment42_3 : List ℕ := [113717, 113719, 113723, 113731, 113749, 113759, 113761, 113777, 113779, 113783, 113797, 113809, 113819, 113837, 113843, 113891, 113899, 113903, 113909]

private theorem segment42_3_eq : primesIn 113711 113911 = segment42_3 := by decide +kernel

private def segment42_4 : List ℕ := [113921, 113933, 113947, 113957, 113963, 113969, 113983, 113989, 114001, 114013, 114031, 114041, 114043, 114067, 114073, 114077, 114083, 114089]

private theorem segment42_4_eq : primesIn 113911 114111 = segment42_4 := by decide +kernel

private def segment42_5 : List ℕ := [114113, 114143, 114157, 114161, 114167, 114193, 114197, 114199, 114203, 114217, 114221, 114229, 114259, 114269, 114277, 114281, 114299]

private theorem segment42_5_eq : primesIn 114111 114311 = segment42_5 := by decide +kernel

private def segment42_6 : List ℕ := [114311, 114319, 114329, 114343, 114371, 114377, 114407, 114419, 114451, 114467, 114473, 114479, 114487, 114493]

private theorem segment42_6_eq : primesIn 114311 114511 = segment42_6 := by decide +kernel

private def segment42_7 : List ℕ := [114547, 114553, 114571, 114577, 114593, 114599, 114601, 114613, 114617, 114641, 114643, 114649, 114659, 114661, 114671, 114679, 114689, 114691]

private theorem segment42_7_eq : primesIn 114511 114711 = segment42_7 := by decide +kernel

private def segment42_8 : List ℕ := [114713, 114743, 114749, 114757, 114761, 114769, 114773, 114781, 114797, 114799, 114809, 114827, 114833, 114847, 114859, 114883, 114889, 114901]

private theorem segment42_8_eq : primesIn 114711 114911 = segment42_8 := by decide +kernel

private def segment42_9 : List ℕ := [114913, 114941, 114967, 114973, 114997, 115001, 115013, 115019, 115021, 115057, 115061, 115067, 115079, 115099]

private theorem segment42_9_eq : primesIn 114911 115111 = segment42_9 := by decide +kernel

private def segment42_10 : List ℕ := [115117, 115123, 115127, 115133, 115151, 115153, 115163, 115183, 115201, 115211, 115223, 115237, 115249, 115259, 115279, 115301, 115303, 115309]

private theorem segment42_10_eq : primesIn 115111 115311 = segment42_10 := by decide +kernel

private def segment42_11 : List ℕ := [115319, 115321, 115327, 115331, 115337, 115343, 115361, 115363, 115399, 115421, 115429, 115459, 115469, 115471, 115499]

private theorem segment42_11_eq : primesIn 115311 115511 = segment42_11 := by decide +kernel

private def segment42_12 : List ℕ := [115513, 115523, 115547, 115553, 115561, 115571, 115589, 115597, 115601, 115603, 115613, 115631, 115637, 115657, 115663, 115679, 115693]

private theorem segment42_12_eq : primesIn 115511 115711 = segment42_12 := by decide +kernel

private def segment42_13 : List ℕ := [115727, 115733, 115741, 115751, 115757, 115763, 115769, 115771, 115777, 115781, 115783, 115793, 115807, 115811, 115823, 115831, 115837, 115849, 115853, 115859, 115861, 115873, 115877, 115879, 115883, 115891, 115901, 115903]

private theorem segment42_13_eq : primesIn 115711 115911 = segment42_13 := by decide +kernel

private def segment42_14 : List ℕ := [115931, 115933, 115963, 115979, 115981, 115987]

private theorem segment42_14_eq : primesIn 115911 116009 = segment42_14 := by decide +kernel

private def primes42_14 : List ℕ := segment42_14

private theorem primes42_14_eq : primesIn 115911 116009 = primes42_14 :=
  segment42_14_eq

private def primes42_13 : List ℕ := segment42_13 ++ primes42_14

private theorem primes42_13_eq : primesIn 115711 116009 = primes42_13 := by
  unfold primes42_13
  exact primesIn_join_checked (a := 115711) (b := 115911) (c := 116009)
    (xs := segment42_13) (ys := primes42_14) (by decide) (by decide)
    segment42_13_eq primes42_14_eq

private def primes42_12 : List ℕ := segment42_12 ++ primes42_13

private theorem primes42_12_eq : primesIn 115511 116009 = primes42_12 := by
  unfold primes42_12
  exact primesIn_join_checked (a := 115511) (b := 115711) (c := 116009)
    (xs := segment42_12) (ys := primes42_13) (by decide) (by decide)
    segment42_12_eq primes42_13_eq

private def primes42_11 : List ℕ := segment42_11 ++ primes42_12

private theorem primes42_11_eq : primesIn 115311 116009 = primes42_11 := by
  unfold primes42_11
  exact primesIn_join_checked (a := 115311) (b := 115511) (c := 116009)
    (xs := segment42_11) (ys := primes42_12) (by decide) (by decide)
    segment42_11_eq primes42_12_eq

private def primes42_10 : List ℕ := segment42_10 ++ primes42_11

private theorem primes42_10_eq : primesIn 115111 116009 = primes42_10 := by
  unfold primes42_10
  exact primesIn_join_checked (a := 115111) (b := 115311) (c := 116009)
    (xs := segment42_10) (ys := primes42_11) (by decide) (by decide)
    segment42_10_eq primes42_11_eq

private def primes42_9 : List ℕ := segment42_9 ++ primes42_10

private theorem primes42_9_eq : primesIn 114911 116009 = primes42_9 := by
  unfold primes42_9
  exact primesIn_join_checked (a := 114911) (b := 115111) (c := 116009)
    (xs := segment42_9) (ys := primes42_10) (by decide) (by decide)
    segment42_9_eq primes42_10_eq

private def primes42_8 : List ℕ := segment42_8 ++ primes42_9

private theorem primes42_8_eq : primesIn 114711 116009 = primes42_8 := by
  unfold primes42_8
  exact primesIn_join_checked (a := 114711) (b := 114911) (c := 116009)
    (xs := segment42_8) (ys := primes42_9) (by decide) (by decide)
    segment42_8_eq primes42_9_eq

private def primes42_7 : List ℕ := segment42_7 ++ primes42_8

private theorem primes42_7_eq : primesIn 114511 116009 = primes42_7 := by
  unfold primes42_7
  exact primesIn_join_checked (a := 114511) (b := 114711) (c := 116009)
    (xs := segment42_7) (ys := primes42_8) (by decide) (by decide)
    segment42_7_eq primes42_8_eq

private def primes42_6 : List ℕ := segment42_6 ++ primes42_7

private theorem primes42_6_eq : primesIn 114311 116009 = primes42_6 := by
  unfold primes42_6
  exact primesIn_join_checked (a := 114311) (b := 114511) (c := 116009)
    (xs := segment42_6) (ys := primes42_7) (by decide) (by decide)
    segment42_6_eq primes42_7_eq

private def primes42_5 : List ℕ := segment42_5 ++ primes42_6

private theorem primes42_5_eq : primesIn 114111 116009 = primes42_5 := by
  unfold primes42_5
  exact primesIn_join_checked (a := 114111) (b := 114311) (c := 116009)
    (xs := segment42_5) (ys := primes42_6) (by decide) (by decide)
    segment42_5_eq primes42_6_eq

private def primes42_4 : List ℕ := segment42_4 ++ primes42_5

private theorem primes42_4_eq : primesIn 113911 116009 = primes42_4 := by
  unfold primes42_4
  exact primesIn_join_checked (a := 113911) (b := 114111) (c := 116009)
    (xs := segment42_4) (ys := primes42_5) (by decide) (by decide)
    segment42_4_eq primes42_5_eq

private def primes42_3 : List ℕ := segment42_3 ++ primes42_4

private theorem primes42_3_eq : primesIn 113711 116009 = primes42_3 := by
  unfold primes42_3
  exact primesIn_join_checked (a := 113711) (b := 113911) (c := 116009)
    (xs := segment42_3) (ys := primes42_4) (by decide) (by decide)
    segment42_3_eq primes42_4_eq

private def primes42_2 : List ℕ := segment42_2 ++ primes42_3

private theorem primes42_2_eq : primesIn 113511 116009 = primes42_2 := by
  unfold primes42_2
  exact primesIn_join_checked (a := 113511) (b := 113711) (c := 116009)
    (xs := segment42_2) (ys := primes42_3) (by decide) (by decide)
    segment42_2_eq primes42_3_eq

private def primes42_1 : List ℕ := segment42_1 ++ primes42_2

private theorem primes42_1_eq : primesIn 113311 116009 = primes42_1 := by
  unfold primes42_1
  exact primesIn_join_checked (a := 113311) (b := 113511) (c := 116009)
    (xs := segment42_1) (ys := primes42_2) (by decide) (by decide)
    segment42_1_eq primes42_2_eq

private def primes42_0 : List ℕ := segment42_0 ++ primes42_1

private theorem primes42_0_eq : primesIn 113111 116009 = primes42_0 := by
  unfold primes42_0
  exact primesIn_join_checked (a := 113111) (b := 113311) (c := 116009)
    (xs := segment42_0) (ys := primes42_1) (by decide) (by decide)
    segment42_0_eq primes42_1_eq

private def lengths42 : List ℕ := [4, 10, 1, 2, 2, 2, 2, 1, 6, 1, 1, 1, 1, 3, 1, 2, 2, 1, 2, 2, 1, 4, 3, 3, 1, 2, 2, 4, 1, 1, 4, 2, 1, 1, 3, 5, 1, 1, 3, 4, 3, 4, 1, 3, 1, 2, 1, 1, 1, 5, 2, 2, 3, 2, 9, 1, 7, 3, 2, 1, 1, 2, 1, 1, 1, 2, 2, 3, 3, 1, 1, 4, 3, 1, 2, 1, 1, 2, 1, 9, 2, 1, 2, 3, 1, 2, 4, 5, 2, 2, 1, 1, 12, 2, 3, 4, 7, 2, 1, 3]

theorem clusterBlock42 :
    VerifiedClusterBlock ⟨4000, 113111, some 113093⟩ ⟨4100, 116009, some 115987⟩ := by
  refine ⟨primes42_0, lengths42, primes42_0_eq, ?_, by decide +kernel⟩
  exact (encodedLengths_eq 4000 100 (by decide) (by decide +kernel)).trans (by decide +kernel)

private def segment43_0 : List ℕ := [116009, 116027, 116041, 116047, 116089, 116099, 116101, 116107, 116113, 116131, 116141, 116159, 116167, 116177, 116189, 116191, 116201]

private theorem segment43_0_eq : primesIn 116009 116209 = segment43_0 := by decide +kernel

private def segment43_1 : List ℕ := [116239, 116243, 116257, 116269, 116273, 116279, 116293, 116329, 116341, 116351, 116359, 116371, 116381, 116387]

private theorem segment43_1_eq : primesIn 116209 116409 = segment43_1 := by decide +kernel

private def segment43_2 : List ℕ := [116411, 116423, 116437, 116443, 116447, 116461, 116471, 116483, 116491, 116507, 116531, 116533, 116537, 116539, 116549, 116579, 116593]

private theorem segment43_2_eq : primesIn 116409 116609 = segment43_2 := by decide +kernel

private def segment43_3 : List ℕ := [116639, 116657, 116663, 116681, 116687, 116689, 116707, 116719, 116731, 116741, 116747, 116789, 116791, 116797, 116803]

private theorem segment43_3_eq : primesIn 116609 116809 = segment43_3 := by decide +kernel

private def segment43_4 : List ℕ := [116819, 116827, 116833, 116849, 116867, 116881, 116903, 116911, 116923, 116927, 116929, 116933, 116953, 116959, 116969, 116981, 116989, 116993]

private theorem segment43_4_eq : primesIn 116809 117009 = segment43_4 := by decide +kernel

private def segment43_5 : List ℕ := [117017, 117023, 117037, 117041, 117043, 117053, 117071, 117101, 117109, 117119, 117127, 117133, 117163, 117167, 117191, 117193, 117203]

private theorem segment43_5_eq : primesIn 117009 117209 = segment43_5 := by decide +kernel

private def segment43_6 : List ℕ := [117209, 117223, 117239, 117241, 117251, 117259, 117269, 117281, 117307, 117319, 117329, 117331, 117353, 117361, 117371, 117373, 117389]

private theorem segment43_6_eq : primesIn 117209 117409 = segment43_6 := by decide +kernel

private def segment43_7 : List ℕ := [117413, 117427, 117431, 117437, 117443, 117497, 117499, 117503, 117511, 117517, 117529, 117539, 117541, 117563, 117571, 117577]

private theorem segment43_7_eq : primesIn 117409 117609 = segment43_7 := by decide +kernel

private def segment43_8 : List ℕ := [117617, 117619, 117643, 117659, 117671, 117673, 117679, 117701, 117703, 117709, 117721, 117727, 117731, 117751, 117757, 117763, 117773, 117779, 117787, 117797]

private theorem segment43_8_eq : primesIn 117609 117809 = segment43_8 := by decide +kernel

private def segment43_9 : List ℕ := [117809, 117811, 117833, 117839, 117841, 117851, 117877, 117881, 117883, 117889, 117899, 117911, 117917, 117937, 117959, 117973, 117977, 117979, 117989, 117991]

private theorem segment43_9_eq : primesIn 117809 118009 = segment43_9 := by decide +kernel

private def segment43_10 : List ℕ := [118033, 118037, 118043, 118051, 118057, 118061, 118081, 118093, 118127, 118147, 118163, 118169, 118171, 118189]

private theorem segment43_10_eq : primesIn 118009 118209 = segment43_10 := by decide +kernel

private def segment43_11 : List ℕ := [118211, 118213, 118219, 118247, 118249, 118253, 118259, 118273, 118277, 118297, 118343, 118361, 118369, 118373, 118387, 118399]

private theorem segment43_11_eq : primesIn 118209 118409 = segment43_11 := by decide +kernel

private def segment43_12 : List ℕ := [118409, 118411, 118423, 118429, 118453, 118457, 118463, 118471, 118493, 118529, 118543, 118549, 118571, 118583, 118589, 118603]

private theorem segment43_12_eq : primesIn 118409 118609 = segment43_12 := by decide +kernel

private def segment43_13 : List ℕ := [118619, 118621, 118633, 118661, 118669, 118673, 118681, 118687, 118691, 118709, 118717, 118739, 118747, 118751, 118757, 118787, 118799, 118801]

private theorem segment43_13_eq : primesIn 118609 118809 = segment43_13 := by decide +kernel

private def segment43_14 : List ℕ := []

private theorem segment43_14_eq : primesIn 118809 118819 = segment43_14 := by decide +kernel

private def primes43_14 : List ℕ := segment43_14

private theorem primes43_14_eq : primesIn 118809 118819 = primes43_14 :=
  segment43_14_eq

private def primes43_13 : List ℕ := segment43_13 ++ primes43_14

private theorem primes43_13_eq : primesIn 118609 118819 = primes43_13 := by
  unfold primes43_13
  exact primesIn_join_checked (a := 118609) (b := 118809) (c := 118819)
    (xs := segment43_13) (ys := primes43_14) (by decide) (by decide)
    segment43_13_eq primes43_14_eq

private def primes43_12 : List ℕ := segment43_12 ++ primes43_13

private theorem primes43_12_eq : primesIn 118409 118819 = primes43_12 := by
  unfold primes43_12
  exact primesIn_join_checked (a := 118409) (b := 118609) (c := 118819)
    (xs := segment43_12) (ys := primes43_13) (by decide) (by decide)
    segment43_12_eq primes43_13_eq

private def primes43_11 : List ℕ := segment43_11 ++ primes43_12

private theorem primes43_11_eq : primesIn 118209 118819 = primes43_11 := by
  unfold primes43_11
  exact primesIn_join_checked (a := 118209) (b := 118409) (c := 118819)
    (xs := segment43_11) (ys := primes43_12) (by decide) (by decide)
    segment43_11_eq primes43_12_eq

private def primes43_10 : List ℕ := segment43_10 ++ primes43_11

private theorem primes43_10_eq : primesIn 118009 118819 = primes43_10 := by
  unfold primes43_10
  exact primesIn_join_checked (a := 118009) (b := 118209) (c := 118819)
    (xs := segment43_10) (ys := primes43_11) (by decide) (by decide)
    segment43_10_eq primes43_11_eq

private def primes43_9 : List ℕ := segment43_9 ++ primes43_10

private theorem primes43_9_eq : primesIn 117809 118819 = primes43_9 := by
  unfold primes43_9
  exact primesIn_join_checked (a := 117809) (b := 118009) (c := 118819)
    (xs := segment43_9) (ys := primes43_10) (by decide) (by decide)
    segment43_9_eq primes43_10_eq

private def primes43_8 : List ℕ := segment43_8 ++ primes43_9

private theorem primes43_8_eq : primesIn 117609 118819 = primes43_8 := by
  unfold primes43_8
  exact primesIn_join_checked (a := 117609) (b := 117809) (c := 118819)
    (xs := segment43_8) (ys := primes43_9) (by decide) (by decide)
    segment43_8_eq primes43_9_eq

private def primes43_7 : List ℕ := segment43_7 ++ primes43_8

private theorem primes43_7_eq : primesIn 117409 118819 = primes43_7 := by
  unfold primes43_7
  exact primesIn_join_checked (a := 117409) (b := 117609) (c := 118819)
    (xs := segment43_7) (ys := primes43_8) (by decide) (by decide)
    segment43_7_eq primes43_8_eq

private def primes43_6 : List ℕ := segment43_6 ++ primes43_7

private theorem primes43_6_eq : primesIn 117209 118819 = primes43_6 := by
  unfold primes43_6
  exact primesIn_join_checked (a := 117209) (b := 117409) (c := 118819)
    (xs := segment43_6) (ys := primes43_7) (by decide) (by decide)
    segment43_6_eq primes43_7_eq

private def primes43_5 : List ℕ := segment43_5 ++ primes43_6

private theorem primes43_5_eq : primesIn 117009 118819 = primes43_5 := by
  unfold primes43_5
  exact primesIn_join_checked (a := 117009) (b := 117209) (c := 118819)
    (xs := segment43_5) (ys := primes43_6) (by decide) (by decide)
    segment43_5_eq primes43_6_eq

private def primes43_4 : List ℕ := segment43_4 ++ primes43_5

private theorem primes43_4_eq : primesIn 116809 118819 = primes43_4 := by
  unfold primes43_4
  exact primesIn_join_checked (a := 116809) (b := 117009) (c := 118819)
    (xs := segment43_4) (ys := primes43_5) (by decide) (by decide)
    segment43_4_eq primes43_5_eq

private def primes43_3 : List ℕ := segment43_3 ++ primes43_4

private theorem primes43_3_eq : primesIn 116609 118819 = primes43_3 := by
  unfold primes43_3
  exact primesIn_join_checked (a := 116609) (b := 116809) (c := 118819)
    (xs := segment43_3) (ys := primes43_4) (by decide) (by decide)
    segment43_3_eq primes43_4_eq

private def primes43_2 : List ℕ := segment43_2 ++ primes43_3

private theorem primes43_2_eq : primesIn 116409 118819 = primes43_2 := by
  unfold primes43_2
  exact primesIn_join_checked (a := 116409) (b := 116609) (c := 118819)
    (xs := segment43_2) (ys := primes43_3) (by decide) (by decide)
    segment43_2_eq primes43_3_eq

private def primes43_1 : List ℕ := segment43_1 ++ primes43_2

private theorem primes43_1_eq : primesIn 116209 118819 = primes43_1 := by
  unfold primes43_1
  exact primesIn_join_checked (a := 116209) (b := 116409) (c := 118819)
    (xs := segment43_1) (ys := primes43_2) (by decide) (by decide)
    segment43_1_eq primes43_2_eq

private def primes43_0 : List ℕ := segment43_0 ++ primes43_1

private theorem primes43_0_eq : primesIn 116009 118819 = primes43_0 := by
  unfold primes43_0
  exact primesIn_join_checked (a := 116009) (b := 116209) (c := 118819)
    (xs := segment43_0) (ys := primes43_1) (by decide) (by decide)
    segment43_0_eq primes43_1_eq

private def lengths43 : List ℕ := [1, 1, 2, 5, 2, 3, 3, 2, 1, 3, 1, 1, 3, 3, 1, 1, 3, 2, 2, 1, 5, 1, 1, 1, 2, 3, 1, 1, 3, 4, 3, 1, 1, 1, 2, 4, 3, 3, 2, 4, 1, 5, 2, 4, 1, 5, 1, 1, 3, 4, 1, 1, 4, 5, 3, 3, 2, 1, 1, 3, 3, 3, 7, 2, 4, 5, 2, 1, 1, 5, 6, 1, 1, 1, 1, 3, 1, 3, 4, 2, 1, 1, 3, 1, 3, 2, 4, 1, 1, 2, 1, 2, 1, 2, 1, 6, 2, 4, 1, 2]

theorem clusterBlock43 :
    VerifiedClusterBlock ⟨4100, 116009, some 115987⟩ ⟨4200, 118819, some 118801⟩ := by
  refine ⟨primes43_0, lengths43, primes43_0_eq, ?_, by decide +kernel⟩
  exact (encodedLengths_eq 4100 100 (by decide) (by decide +kernel)).trans (by decide +kernel)

private def segment44_0 : List ℕ := [118819, 118831, 118843, 118861, 118873, 118891, 118897, 118901, 118903, 118907, 118913, 118927, 118931, 118967, 118973]

private theorem segment44_0_eq : primesIn 118819 119019 = segment44_0 := by decide +kernel

private def segment44_1 : List ℕ := [119027, 119033, 119039, 119047, 119057, 119069, 119083, 119087, 119089, 119099, 119101, 119107, 119129, 119131, 119159, 119173, 119179, 119183, 119191]

private theorem segment44_1_eq : primesIn 119019 119219 = segment44_1 := by decide +kernel

private def segment44_2 : List ℕ := [119227, 119233, 119237, 119243, 119267, 119291, 119293, 119297, 119299, 119311, 119321, 119359, 119363, 119389, 119417]

private theorem segment44_2_eq : primesIn 119219 119419 = segment44_2 := by decide +kernel

private def segment44_3 : List ℕ := [119419, 119429, 119447, 119489, 119503, 119513, 119533, 119549, 119551, 119557, 119563, 119569, 119591, 119611, 119617]

private theorem segment44_3_eq : primesIn 119419 119619 = segment44_3 := by decide +kernel

private def segment44_4 : List ℕ := [119627, 119633, 119653, 119657, 119659, 119671, 119677, 119687, 119689, 119699, 119701, 119723, 119737, 119747, 119759, 119771, 119773, 119783, 119797, 119809, 119813]

private theorem segment44_4_eq : primesIn 119619 119819 = segment44_4 := by decide +kernel

private def segment44_5 : List ℕ := [119827, 119831, 119839, 119849, 119851, 119869, 119881, 119891, 119921, 119923, 119929, 119953, 119963, 119971, 119981, 119983, 119993, 120011, 120017]

private theorem segment44_5_eq : primesIn 119819 120019 = segment44_5 := by decide +kernel

private def segment44_6 : List ℕ := [120041, 120047, 120049, 120067, 120077, 120079, 120091, 120097, 120103, 120121, 120157, 120163, 120167, 120181, 120193, 120199, 120209]

private theorem segment44_6_eq : primesIn 120019 120219 = segment44_6 := by decide +kernel

private def segment44_7 : List ℕ := [120223, 120233, 120247, 120277, 120283, 120293, 120299, 120319, 120331, 120349, 120371, 120383, 120391, 120397, 120401, 120413]

private theorem segment44_7_eq : primesIn 120219 120419 = segment44_7 := by decide +kernel

private def segment44_8 : List ℕ := [120427, 120431, 120473, 120503, 120511, 120539, 120551, 120557, 120563, 120569, 120577, 120587, 120607]

private theorem segment44_8_eq : primesIn 120419 120619 = segment44_8 := by decide +kernel

private def segment44_9 : List ℕ := [120619, 120623, 120641, 120647, 120661, 120671, 120677, 120689, 120691, 120709, 120713, 120721, 120737, 120739, 120749, 120763, 120767, 120779, 120811, 120817]

private theorem segment44_9_eq : primesIn 120619 120819 = segment44_9 := by decide +kernel

private def segment44_10 : List ℕ := [120823, 120829, 120833, 120847, 120851, 120863, 120871, 120877, 120889, 120899, 120907, 120917, 120919, 120929, 120937, 120941, 120943, 120947, 120977, 120997, 121001, 121007, 121013]

private theorem segment44_10_eq : primesIn 120819 121019 = segment44_10 := by decide +kernel

private def segment44_11 : List ℕ := [121019, 121021, 121039, 121061, 121063, 121067, 121081, 121123, 121139, 121151, 121157, 121169, 121171, 121181, 121189]

private theorem segment44_11_eq : primesIn 121019 121219 = segment44_11 := by decide +kernel

private def segment44_12 : List ℕ := [121229, 121259, 121267, 121271, 121283, 121291, 121309, 121313, 121321, 121327, 121333, 121343, 121349, 121351, 121357, 121367, 121369, 121379, 121403]

private theorem segment44_12_eq : primesIn 121219 121419 = segment44_12 := by decide +kernel

private def segment44_13 : List ℕ := [121421, 121439, 121441, 121447, 121453, 121469, 121487, 121493, 121501, 121507, 121523, 121531, 121547, 121553, 121559, 121571, 121577, 121579, 121591, 121607, 121609]

private theorem segment44_13_eq : primesIn 121419 121619 = segment44_13 := by decide +kernel

private def segment44_14 : List ℕ := [121621, 121631, 121633, 121637]

private theorem segment44_14_eq : primesIn 121619 121661 = segment44_14 := by decide +kernel

private def primes44_14 : List ℕ := segment44_14

private theorem primes44_14_eq : primesIn 121619 121661 = primes44_14 :=
  segment44_14_eq

private def primes44_13 : List ℕ := segment44_13 ++ primes44_14

private theorem primes44_13_eq : primesIn 121419 121661 = primes44_13 := by
  unfold primes44_13
  exact primesIn_join_checked (a := 121419) (b := 121619) (c := 121661)
    (xs := segment44_13) (ys := primes44_14) (by decide) (by decide)
    segment44_13_eq primes44_14_eq

private def primes44_12 : List ℕ := segment44_12 ++ primes44_13

private theorem primes44_12_eq : primesIn 121219 121661 = primes44_12 := by
  unfold primes44_12
  exact primesIn_join_checked (a := 121219) (b := 121419) (c := 121661)
    (xs := segment44_12) (ys := primes44_13) (by decide) (by decide)
    segment44_12_eq primes44_13_eq

private def primes44_11 : List ℕ := segment44_11 ++ primes44_12

private theorem primes44_11_eq : primesIn 121019 121661 = primes44_11 := by
  unfold primes44_11
  exact primesIn_join_checked (a := 121019) (b := 121219) (c := 121661)
    (xs := segment44_11) (ys := primes44_12) (by decide) (by decide)
    segment44_11_eq primes44_12_eq

private def primes44_10 : List ℕ := segment44_10 ++ primes44_11

private theorem primes44_10_eq : primesIn 120819 121661 = primes44_10 := by
  unfold primes44_10
  exact primesIn_join_checked (a := 120819) (b := 121019) (c := 121661)
    (xs := segment44_10) (ys := primes44_11) (by decide) (by decide)
    segment44_10_eq primes44_11_eq

private def primes44_9 : List ℕ := segment44_9 ++ primes44_10

private theorem primes44_9_eq : primesIn 120619 121661 = primes44_9 := by
  unfold primes44_9
  exact primesIn_join_checked (a := 120619) (b := 120819) (c := 121661)
    (xs := segment44_9) (ys := primes44_10) (by decide) (by decide)
    segment44_9_eq primes44_10_eq

private def primes44_8 : List ℕ := segment44_8 ++ primes44_9

private theorem primes44_8_eq : primesIn 120419 121661 = primes44_8 := by
  unfold primes44_8
  exact primesIn_join_checked (a := 120419) (b := 120619) (c := 121661)
    (xs := segment44_8) (ys := primes44_9) (by decide) (by decide)
    segment44_8_eq primes44_9_eq

private def primes44_7 : List ℕ := segment44_7 ++ primes44_8

private theorem primes44_7_eq : primesIn 120219 121661 = primes44_7 := by
  unfold primes44_7
  exact primesIn_join_checked (a := 120219) (b := 120419) (c := 121661)
    (xs := segment44_7) (ys := primes44_8) (by decide) (by decide)
    segment44_7_eq primes44_8_eq

private def primes44_6 : List ℕ := segment44_6 ++ primes44_7

private theorem primes44_6_eq : primesIn 120019 121661 = primes44_6 := by
  unfold primes44_6
  exact primesIn_join_checked (a := 120019) (b := 120219) (c := 121661)
    (xs := segment44_6) (ys := primes44_7) (by decide) (by decide)
    segment44_6_eq primes44_7_eq

private def primes44_5 : List ℕ := segment44_5 ++ primes44_6

private theorem primes44_5_eq : primesIn 119819 121661 = primes44_5 := by
  unfold primes44_5
  exact primesIn_join_checked (a := 119819) (b := 120019) (c := 121661)
    (xs := segment44_5) (ys := primes44_6) (by decide) (by decide)
    segment44_5_eq primes44_6_eq

private def primes44_4 : List ℕ := segment44_4 ++ primes44_5

private theorem primes44_4_eq : primesIn 119619 121661 = primes44_4 := by
  unfold primes44_4
  exact primesIn_join_checked (a := 119619) (b := 119819) (c := 121661)
    (xs := segment44_4) (ys := primes44_5) (by decide) (by decide)
    segment44_4_eq primes44_5_eq

private def primes44_3 : List ℕ := segment44_3 ++ primes44_4

private theorem primes44_3_eq : primesIn 119419 121661 = primes44_3 := by
  unfold primes44_3
  exact primesIn_join_checked (a := 119419) (b := 119619) (c := 121661)
    (xs := segment44_3) (ys := primes44_4) (by decide) (by decide)
    segment44_3_eq primes44_4_eq

private def primes44_2 : List ℕ := segment44_2 ++ primes44_3

private theorem primes44_2_eq : primesIn 119219 121661 = primes44_2 := by
  unfold primes44_2
  exact primesIn_join_checked (a := 119219) (b := 119419) (c := 121661)
    (xs := segment44_2) (ys := primes44_3) (by decide) (by decide)
    segment44_2_eq primes44_3_eq

private def primes44_1 : List ℕ := segment44_1 ++ primes44_2

private theorem primes44_1_eq : primesIn 119019 121661 = primes44_1 := by
  unfold primes44_1
  exact primesIn_join_checked (a := 119019) (b := 119219) (c := 121661)
    (xs := segment44_1) (ys := primes44_2) (by decide) (by decide)
    segment44_1_eq primes44_2_eq

private def primes44_0 : List ℕ := segment44_0 ++ primes44_1

private theorem primes44_0_eq : primesIn 118819 121661 = primes44_0 := by
  unfold primes44_0
  exact primesIn_join_checked (a := 118819) (b := 119019) (c := 121661)
    (xs := segment44_0) (ys := primes44_1) (by decide) (by decide)
    segment44_0_eq primes44_1_eq

private def lengths44 : List ℕ := [1, 1, 1, 1, 1, 6, 2, 2, 5, 1, 6, 2, 1, 4, 4, 1, 4, 2, 2, 1, 3, 1, 1, 2, 1, 5, 1, 4, 3, 6, 1, 2, 1, 3, 1, 2, 5, 1, 2, 3, 6, 2, 3, 3, 3, 1, 3, 1, 3, 2, 1, 4, 1, 1, 1, 1, 4, 1, 2, 1, 2, 1, 6, 1, 2, 2, 3, 2, 3, 3, 2, 1, 5, 2, 3, 10, 1, 6, 1, 3, 1, 1, 1, 2, 4, 1, 3, 2, 12, 1, 1, 4, 1, 4, 2, 3, 3, 1, 2, 4]

theorem clusterBlock44 :
    VerifiedClusterBlock ⟨4200, 118819, some 118801⟩ ⟨4300, 121661, some 121637⟩ := by
  refine ⟨primes44_0, lengths44, primes44_0_eq, ?_, by decide +kernel⟩
  exact (encodedLengths_eq 4200 100 (by decide) (by decide +kernel)).trans (by decide +kernel)
