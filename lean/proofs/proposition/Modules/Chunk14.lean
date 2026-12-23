import Blocks

private def segment70_0 : List ℕ := [190633, 190639, 190649, 190657, 190667, 190669, 190699, 190709, 190711, 190717, 190753, 190759, 190763, 190769, 190783, 190787, 190793, 190807, 190811, 190823, 190829]

private theorem segment70_0_eq : primesIn 190633 190833 = segment70_0 := by decide +kernel

private def segment70_1 : List ℕ := [190837, 190843, 190871, 190889, 190891, 190901, 190909, 190913, 190921, 190979, 190997, 191021, 191027]

private theorem segment70_1_eq : primesIn 190833 191033 = segment70_1 := by decide +kernel

private def segment70_2 : List ℕ := [191033, 191039, 191047, 191057, 191071, 191089, 191099, 191119, 191123, 191137, 191141, 191143, 191161, 191173, 191189, 191227, 191231]

private theorem segment70_2_eq : primesIn 191033 191233 = segment70_2 := by decide +kernel

private def segment70_3 : List ℕ := [191237, 191249, 191251, 191281, 191297, 191299, 191339, 191341, 191353, 191413]

private theorem segment70_3_eq : primesIn 191233 191433 = segment70_3 := by decide +kernel

private def segment70_4 : List ℕ := [191441, 191447, 191449, 191453, 191459, 191461, 191467, 191473, 191491, 191497, 191507, 191509, 191519, 191531, 191533, 191537, 191551, 191561, 191563, 191579, 191599, 191621, 191627]

private theorem segment70_4_eq : primesIn 191433 191633 = segment70_4 := by decide +kernel

private def segment70_5 : List ℕ := [191657, 191669, 191671, 191677, 191689, 191693, 191699, 191707, 191717, 191747, 191749, 191773, 191783, 191791, 191801, 191803, 191827, 191831]

private theorem segment70_5_eq : primesIn 191633 191833 = segment70_5 := by decide +kernel

private def segment70_6 : List ℕ := [191833, 191837, 191861, 191899, 191903, 191911, 191929, 191953, 191969, 191977, 191999, 192007, 192013, 192029]

private theorem segment70_6_eq : primesIn 191833 192033 = segment70_6 := by decide +kernel

private def segment70_7 : List ℕ := [192037, 192043, 192047, 192053, 192091, 192097, 192103, 192113, 192121, 192133, 192149, 192161, 192173, 192187, 192191, 192193, 192229]

private theorem segment70_7_eq : primesIn 192033 192233 = segment70_7 := by decide +kernel

private def segment70_8 : List ℕ := [192233, 192239, 192251, 192259, 192263, 192271, 192307, 192317, 192319, 192323, 192341, 192343, 192347, 192373, 192377, 192383, 192391, 192407, 192431]

private theorem segment70_8_eq : primesIn 192233 192433 = segment70_8 := by decide +kernel

private def segment70_9 : List ℕ := [192461, 192463, 192497, 192499, 192529, 192539, 192547, 192553, 192557, 192571, 192581, 192583, 192587, 192601, 192611, 192613, 192617, 192629, 192631]

private theorem segment70_9_eq : primesIn 192433 192633 = segment70_9 := by decide +kernel

private def segment70_10 : List ℕ := [192637, 192667, 192677, 192697, 192737, 192743, 192749, 192757, 192767, 192781, 192791, 192799, 192811, 192817]

private theorem segment70_10_eq : primesIn 192633 192833 = segment70_10 := by decide +kernel

private def segment70_11 : List ℕ := [192833, 192847, 192853, 192859, 192877, 192883, 192887, 192889, 192917, 192923, 192931, 192949, 192961, 192971, 192977, 192979, 192991, 193003, 193009, 193013, 193031]

private theorem segment70_11_eq : primesIn 192833 193033 = segment70_11 := by decide +kernel

private def segment70_12 : List ℕ := [193043, 193051, 193057, 193073, 193093, 193133, 193139, 193147, 193153, 193163, 193181, 193183, 193189, 193201]

private theorem segment70_12_eq : primesIn 193033 193233 = segment70_12 := by decide +kernel

private def segment70_13 : List ℕ := [193243, 193247, 193261, 193283, 193301, 193327, 193337, 193357, 193367, 193373, 193379, 193381, 193387, 193393, 193423]

private theorem segment70_13_eq : primesIn 193233 193433 = segment70_13 := by decide +kernel

private def segment70_14 : List ℕ := [193433, 193441, 193447, 193451, 193463, 193469, 193493, 193507, 193513, 193541, 193549, 193559, 193573, 193577, 193597, 193601, 193603, 193607, 193619]

private theorem segment70_14_eq : primesIn 193433 193633 = segment70_14 := by decide +kernel

private def segment70_15 : List ℕ := [193649, 193663]

private theorem segment70_15_eq : primesIn 193633 193679 = segment70_15 := by decide +kernel

private def primes70_15 : List ℕ := segment70_15

private theorem primes70_15_eq : primesIn 193633 193679 = primes70_15 :=
  segment70_15_eq

private def primes70_14 : List ℕ := segment70_14 ++ primes70_15

private theorem primes70_14_eq : primesIn 193433 193679 = primes70_14 := by
  unfold primes70_14
  exact primesIn_join_checked (a := 193433) (b := 193633) (c := 193679)
    (xs := segment70_14) (ys := primes70_15) (by decide) (by decide)
    segment70_14_eq primes70_15_eq

private def primes70_13 : List ℕ := segment70_13 ++ primes70_14

private theorem primes70_13_eq : primesIn 193233 193679 = primes70_13 := by
  unfold primes70_13
  exact primesIn_join_checked (a := 193233) (b := 193433) (c := 193679)
    (xs := segment70_13) (ys := primes70_14) (by decide) (by decide)
    segment70_13_eq primes70_14_eq

private def primes70_12 : List ℕ := segment70_12 ++ primes70_13

private theorem primes70_12_eq : primesIn 193033 193679 = primes70_12 := by
  unfold primes70_12
  exact primesIn_join_checked (a := 193033) (b := 193233) (c := 193679)
    (xs := segment70_12) (ys := primes70_13) (by decide) (by decide)
    segment70_12_eq primes70_13_eq

private def primes70_11 : List ℕ := segment70_11 ++ primes70_12

private theorem primes70_11_eq : primesIn 192833 193679 = primes70_11 := by
  unfold primes70_11
  exact primesIn_join_checked (a := 192833) (b := 193033) (c := 193679)
    (xs := segment70_11) (ys := primes70_12) (by decide) (by decide)
    segment70_11_eq primes70_12_eq

private def primes70_10 : List ℕ := segment70_10 ++ primes70_11

private theorem primes70_10_eq : primesIn 192633 193679 = primes70_10 := by
  unfold primes70_10
  exact primesIn_join_checked (a := 192633) (b := 192833) (c := 193679)
    (xs := segment70_10) (ys := primes70_11) (by decide) (by decide)
    segment70_10_eq primes70_11_eq

private def primes70_9 : List ℕ := segment70_9 ++ primes70_10

private theorem primes70_9_eq : primesIn 192433 193679 = primes70_9 := by
  unfold primes70_9
  exact primesIn_join_checked (a := 192433) (b := 192633) (c := 193679)
    (xs := segment70_9) (ys := primes70_10) (by decide) (by decide)
    segment70_9_eq primes70_10_eq

private def primes70_8 : List ℕ := segment70_8 ++ primes70_9

private theorem primes70_8_eq : primesIn 192233 193679 = primes70_8 := by
  unfold primes70_8
  exact primesIn_join_checked (a := 192233) (b := 192433) (c := 193679)
    (xs := segment70_8) (ys := primes70_9) (by decide) (by decide)
    segment70_8_eq primes70_9_eq

private def primes70_7 : List ℕ := segment70_7 ++ primes70_8

private theorem primes70_7_eq : primesIn 192033 193679 = primes70_7 := by
  unfold primes70_7
  exact primesIn_join_checked (a := 192033) (b := 192233) (c := 193679)
    (xs := segment70_7) (ys := primes70_8) (by decide) (by decide)
    segment70_7_eq primes70_8_eq

private def primes70_6 : List ℕ := segment70_6 ++ primes70_7

private theorem primes70_6_eq : primesIn 191833 193679 = primes70_6 := by
  unfold primes70_6
  exact primesIn_join_checked (a := 191833) (b := 192033) (c := 193679)
    (xs := segment70_6) (ys := primes70_7) (by decide) (by decide)
    segment70_6_eq primes70_7_eq

private def primes70_5 : List ℕ := segment70_5 ++ primes70_6

private theorem primes70_5_eq : primesIn 191633 193679 = primes70_5 := by
  unfold primes70_5
  exact primesIn_join_checked (a := 191633) (b := 191833) (c := 193679)
    (xs := segment70_5) (ys := primes70_6) (by decide) (by decide)
    segment70_5_eq primes70_6_eq

private def primes70_4 : List ℕ := segment70_4 ++ primes70_5

private theorem primes70_4_eq : primesIn 191433 193679 = primes70_4 := by
  unfold primes70_4
  exact primesIn_join_checked (a := 191433) (b := 191633) (c := 193679)
    (xs := segment70_4) (ys := primes70_5) (by decide) (by decide)
    segment70_4_eq primes70_5_eq

private def primes70_3 : List ℕ := segment70_3 ++ primes70_4

private theorem primes70_3_eq : primesIn 191233 193679 = primes70_3 := by
  unfold primes70_3
  exact primesIn_join_checked (a := 191233) (b := 191433) (c := 193679)
    (xs := segment70_3) (ys := primes70_4) (by decide) (by decide)
    segment70_3_eq primes70_4_eq

private def primes70_2 : List ℕ := segment70_2 ++ primes70_3

private theorem primes70_2_eq : primesIn 191033 193679 = primes70_2 := by
  unfold primes70_2
  exact primesIn_join_checked (a := 191033) (b := 191233) (c := 193679)
    (xs := segment70_2) (ys := primes70_3) (by decide) (by decide)
    segment70_2_eq primes70_3_eq

private def primes70_1 : List ℕ := segment70_1 ++ primes70_2

private theorem primes70_1_eq : primesIn 190833 193679 = primes70_1 := by
  unfold primes70_1
  exact primesIn_join_checked (a := 190833) (b := 191033) (c := 193679)
    (xs := segment70_1) (ys := primes70_2) (by decide) (by decide)
    segment70_1_eq primes70_2_eq

private def primes70_0 : List ℕ := segment70_0 ++ primes70_1

private theorem primes70_0_eq : primesIn 190633 193679 = primes70_0 := by
  unfold primes70_0
  exact primesIn_join_checked (a := 190633) (b := 190833) (c := 193679)
    (xs := segment70_0) (ys := primes70_1) (by decide) (by decide)
    segment70_0_eq primes70_1_eq

private def lengths70 : List ℕ := [6, 4, 4, 3, 2, 4, 1, 6, 1, 1, 6, 1, 2, 2, 3, 1, 1, 1, 3, 2, 1, 2, 2, 1, 1, 8, 5, 3, 3, 1, 1, 2, 1, 3, 5, 2, 5, 4, 1, 3, 1, 1, 2, 3, 5, 5, 1, 1, 1, 1, 3, 3, 4, 4, 3, 4, 1, 1, 2, 2, 5, 4, 4, 3, 2, 1, 5, 3, 2, 1, 3, 4, 3, 1, 4, 1, 3, 1, 3, 1, 1, 5, 3, 1, 2, 1, 1, 1, 2, 7, 5, 2, 1, 2, 3, 2, 4, 1, 1, 1]

theorem clusterBlock70 :
    VerifiedClusterBlock ⟨6800, 190633, some 190613⟩ ⟨6900, 193679, some 193663⟩ := by
  refine ⟨primes70_0, lengths70, primes70_0_eq, ?_, by decide +kernel⟩
  exact (encodedLengths_eq 6800 100 (by decide) (by decide +kernel)).trans (by decide +kernel)

private def segment71_0 : List ℕ := [193679, 193703, 193723, 193727, 193741, 193751, 193757, 193763, 193771, 193789, 193793, 193799, 193811, 193813, 193841, 193847, 193859, 193861, 193871, 193873, 193877]

private theorem segment71_0_eq : primesIn 193679 193879 = segment71_0 := by decide +kernel

private def segment71_1 : List ℕ := [193883, 193891, 193937, 193939, 193943, 193951, 193957, 193979, 193993, 194003, 194017, 194027, 194057, 194069, 194071]

private theorem segment71_1_eq : primesIn 193879 194079 = segment71_1 := by decide +kernel

private def segment71_2 : List ℕ := [194083, 194087, 194093, 194101, 194113, 194119, 194141, 194149, 194167, 194179, 194197, 194203, 194239, 194263, 194267, 194269]

private theorem segment71_2_eq : primesIn 194079 194279 = segment71_2 := by decide +kernel

private def segment71_3 : List ℕ := [194309, 194323, 194353, 194371, 194377, 194413, 194431, 194443, 194471]

private theorem segment71_3_eq : primesIn 194279 194479 = segment71_3 := by decide +kernel

private def segment71_4 : List ℕ := [194479, 194483, 194507, 194521, 194527, 194543, 194569, 194581, 194591, 194609, 194647, 194653, 194659, 194671]

private theorem segment71_4_eq : primesIn 194479 194679 = segment71_4 := by decide +kernel

private def segment71_5 : List ℕ := [194681, 194683, 194687, 194707, 194713, 194717, 194723, 194729, 194749, 194767, 194771, 194809, 194813, 194819, 194827, 194839, 194861, 194863, 194867, 194869]

private theorem segment71_5_eq : primesIn 194679 194879 = segment71_5 := by decide +kernel

private def segment71_6 : List ℕ := [194891, 194899, 194911, 194917, 194933, 194963, 194977, 194981, 194989, 195023, 195029, 195043, 195047, 195049, 195053, 195071, 195077]

private theorem segment71_6_eq : primesIn 194879 195079 = segment71_6 := by decide +kernel

private def segment71_7 : List ℕ := [195089, 195103, 195121, 195127, 195131, 195137, 195157, 195161, 195163, 195193, 195197, 195203, 195229, 195241, 195253, 195259, 195271, 195277]

private theorem segment71_7_eq : primesIn 195079 195279 = segment71_7 := by decide +kernel

private def segment71_8 : List ℕ := [195281, 195311, 195319, 195329, 195341, 195343, 195353, 195359, 195389, 195401, 195407, 195413, 195427, 195443, 195457, 195469]

private theorem segment71_8_eq : primesIn 195279 195479 = segment71_8 := by decide +kernel

private def segment71_9 : List ℕ := [195479, 195493, 195497, 195511, 195527, 195539, 195541, 195581, 195593, 195599, 195659, 195677]

private theorem segment71_9_eq : primesIn 195479 195679 = segment71_9 := by decide +kernel

private def segment71_10 : List ℕ := [195691, 195697, 195709, 195731, 195733, 195737, 195739, 195743, 195751, 195761, 195781, 195787, 195791, 195809, 195817, 195863, 195869]

private theorem segment71_10_eq : primesIn 195679 195879 = segment71_10 := by decide +kernel

private def segment71_11 : List ℕ := [195883, 195887, 195893, 195907, 195913, 195919, 195929, 195931, 195967, 195971, 195973, 195977, 195991, 195997, 196003, 196033, 196039, 196043, 196051, 196073]

private theorem segment71_11_eq : primesIn 195879 196079 = segment71_11 := by decide +kernel

private def segment71_12 : List ℕ := [196081, 196087, 196111, 196117, 196139, 196159, 196169, 196171, 196177, 196181, 196187, 196193, 196201, 196247, 196271, 196277]

private theorem segment71_12_eq : primesIn 196079 196279 = segment71_12 := by decide +kernel

private def segment71_13 : List ℕ := [196279, 196291, 196303, 196307, 196331, 196337, 196379, 196387, 196429, 196439, 196453, 196459]

private theorem segment71_13_eq : primesIn 196279 196477 = segment71_13 := by decide +kernel

private def primes71_13 : List ℕ := segment71_13

private theorem primes71_13_eq : primesIn 196279 196477 = primes71_13 :=
  segment71_13_eq

private def primes71_12 : List ℕ := segment71_12 ++ primes71_13

private theorem primes71_12_eq : primesIn 196079 196477 = primes71_12 := by
  unfold primes71_12
  exact primesIn_join_checked (a := 196079) (b := 196279) (c := 196477)
    (xs := segment71_12) (ys := primes71_13) (by decide) (by decide)
    segment71_12_eq primes71_13_eq

private def primes71_11 : List ℕ := segment71_11 ++ primes71_12

private theorem primes71_11_eq : primesIn 195879 196477 = primes71_11 := by
  unfold primes71_11
  exact primesIn_join_checked (a := 195879) (b := 196079) (c := 196477)
    (xs := segment71_11) (ys := primes71_12) (by decide) (by decide)
    segment71_11_eq primes71_12_eq

private def primes71_10 : List ℕ := segment71_10 ++ primes71_11

private theorem primes71_10_eq : primesIn 195679 196477 = primes71_10 := by
  unfold primes71_10
  exact primesIn_join_checked (a := 195679) (b := 195879) (c := 196477)
    (xs := segment71_10) (ys := primes71_11) (by decide) (by decide)
    segment71_10_eq primes71_11_eq

private def primes71_9 : List ℕ := segment71_9 ++ primes71_10

private theorem primes71_9_eq : primesIn 195479 196477 = primes71_9 := by
  unfold primes71_9
  exact primesIn_join_checked (a := 195479) (b := 195679) (c := 196477)
    (xs := segment71_9) (ys := primes71_10) (by decide) (by decide)
    segment71_9_eq primes71_10_eq

private def primes71_8 : List ℕ := segment71_8 ++ primes71_9

private theorem primes71_8_eq : primesIn 195279 196477 = primes71_8 := by
  unfold primes71_8
  exact primesIn_join_checked (a := 195279) (b := 195479) (c := 196477)
    (xs := segment71_8) (ys := primes71_9) (by decide) (by decide)
    segment71_8_eq primes71_9_eq

private def primes71_7 : List ℕ := segment71_7 ++ primes71_8

private theorem primes71_7_eq : primesIn 195079 196477 = primes71_7 := by
  unfold primes71_7
  exact primesIn_join_checked (a := 195079) (b := 195279) (c := 196477)
    (xs := segment71_7) (ys := primes71_8) (by decide) (by decide)
    segment71_7_eq primes71_8_eq

private def primes71_6 : List ℕ := segment71_6 ++ primes71_7

private theorem primes71_6_eq : primesIn 194879 196477 = primes71_6 := by
  unfold primes71_6
  exact primesIn_join_checked (a := 194879) (b := 195079) (c := 196477)
    (xs := segment71_6) (ys := primes71_7) (by decide) (by decide)
    segment71_6_eq primes71_7_eq

private def primes71_5 : List ℕ := segment71_5 ++ primes71_6

private theorem primes71_5_eq : primesIn 194679 196477 = primes71_5 := by
  unfold primes71_5
  exact primesIn_join_checked (a := 194679) (b := 194879) (c := 196477)
    (xs := segment71_5) (ys := primes71_6) (by decide) (by decide)
    segment71_5_eq primes71_6_eq

private def primes71_4 : List ℕ := segment71_4 ++ primes71_5

private theorem primes71_4_eq : primesIn 194479 196477 = primes71_4 := by
  unfold primes71_4
  exact primesIn_join_checked (a := 194479) (b := 194679) (c := 196477)
    (xs := segment71_4) (ys := primes71_5) (by decide) (by decide)
    segment71_4_eq primes71_5_eq

private def primes71_3 : List ℕ := segment71_3 ++ primes71_4

private theorem primes71_3_eq : primesIn 194279 196477 = primes71_3 := by
  unfold primes71_3
  exact primesIn_join_checked (a := 194279) (b := 194479) (c := 196477)
    (xs := segment71_3) (ys := primes71_4) (by decide) (by decide)
    segment71_3_eq primes71_4_eq

private def primes71_2 : List ℕ := segment71_2 ++ primes71_3

private theorem primes71_2_eq : primesIn 194079 196477 = primes71_2 := by
  unfold primes71_2
  exact primesIn_join_checked (a := 194079) (b := 194279) (c := 196477)
    (xs := segment71_2) (ys := primes71_3) (by decide) (by decide)
    segment71_2_eq primes71_3_eq

private def primes71_1 : List ℕ := segment71_1 ++ primes71_2

private theorem primes71_1_eq : primesIn 193879 196477 = primes71_1 := by
  unfold primes71_1
  exact primesIn_join_checked (a := 193879) (b := 194079) (c := 196477)
    (xs := segment71_1) (ys := primes71_2) (by decide) (by decide)
    segment71_1_eq primes71_2_eq

private def primes71_0 : List ℕ := segment71_0 ++ primes71_1

private theorem primes71_0_eq : primesIn 193679 196477 = primes71_0 := by
  unfold primes71_0
  exact primesIn_join_checked (a := 193679) (b := 193879) (c := 196477)
    (xs := segment71_0) (ys := primes71_1) (by decide) (by decide)
    segment71_0_eq primes71_1_eq

private def lengths71 : List ℕ := [1, 1, 2, 5, 3, 2, 2, 7, 5, 1, 2, 2, 1, 2, 4, 2, 2, 1, 1, 2, 1, 3, 1, 1, 1, 2, 1, 1, 1, 3, 1, 2, 1, 1, 2, 1, 3, 4, 5, 1, 2, 4, 1, 4, 2, 2, 1, 1, 3, 2, 4, 2, 1, 1, 4, 3, 3, 1, 1, 2, 3, 3, 4, 1, 3, 1, 1, 1, 2, 2, 1, 1, 2, 1, 2, 1, 1, 2, 1, 7, 3, 2, 2, 3, 5, 4, 3, 4, 3, 2, 1, 8, 1, 3, 1, 2, 2, 2, 2, 2]

theorem clusterBlock71 :
    VerifiedClusterBlock ⟨6900, 193679, some 193663⟩ ⟨7000, 196477, some 196459⟩ := by
  refine ⟨primes71_0, lengths71, primes71_0_eq, ?_, by decide +kernel⟩
  exact (encodedLengths_eq 6900 100 (by decide) (by decide +kernel)).trans (by decide +kernel)

private def segment72_0 : List ℕ := [196477, 196499, 196501, 196519, 196523, 196541, 196543, 196549, 196561, 196579, 196583, 196597, 196613, 196643, 196657, 196661, 196663]

private theorem segment72_0_eq : primesIn 196477 196677 = segment72_0 := by decide +kernel

private def segment72_1 : List ℕ := [196681, 196687, 196699, 196709, 196717, 196727, 196739, 196751, 196769, 196771, 196799, 196817, 196831, 196837, 196853, 196871, 196873]

private theorem segment72_1_eq : primesIn 196677 196877 = segment72_1 := by decide +kernel

private def segment72_2 : List ℕ := [196879, 196901, 196907, 196919, 196927, 196961, 196991, 196993, 197003, 197009, 197023, 197033, 197059, 197063]

private theorem segment72_2_eq : primesIn 196877 197077 = segment72_2 := by decide +kernel

private def segment72_3 : List ℕ := [197077, 197083, 197089, 197101, 197117, 197123, 197137, 197147, 197159, 197161, 197203, 197207, 197221, 197233, 197243, 197257, 197261, 197269, 197273]

private theorem segment72_3_eq : primesIn 197077 197277 = segment72_3 := by decide +kernel

private def segment72_4 : List ℕ := [197279, 197293, 197297, 197299, 197311, 197339, 197341, 197347, 197359, 197369, 197371, 197381, 197383, 197389, 197419, 197423, 197441, 197453]

private theorem segment72_4_eq : primesIn 197277 197477 = segment72_4 := by decide +kernel

private def segment72_5 : List ℕ := [197479, 197507, 197521, 197539, 197551, 197567, 197569, 197573, 197597, 197599, 197609, 197621, 197641, 197647, 197651]

private theorem segment72_5_eq : primesIn 197477 197677 = segment72_5 := by decide +kernel

private def segment72_6 : List ℕ := [197677, 197683, 197689, 197699, 197711, 197713, 197741, 197753, 197759, 197767, 197773, 197779, 197803, 197807, 197831, 197837]

private theorem segment72_6_eq : primesIn 197677 197877 = segment72_6 := by decide +kernel

private def segment72_7 : List ℕ := [197887, 197891, 197893, 197909, 197921, 197927, 197933, 197947, 197957, 197959, 197963, 197969, 197971, 198013, 198017, 198031, 198043, 198047, 198073]

private theorem segment72_7_eq : primesIn 197877 198077 = segment72_7 := by decide +kernel

private def segment72_8 : List ℕ := [198083, 198091, 198097, 198109, 198127, 198139, 198173, 198179, 198193, 198197, 198221, 198223, 198241, 198251, 198257, 198259]

private theorem segment72_8_eq : primesIn 198077 198277 = segment72_8 := by decide +kernel

private def segment72_9 : List ℕ := [198277, 198281, 198301, 198313, 198323, 198337, 198347, 198349, 198377, 198391, 198397, 198409, 198413, 198427, 198437, 198439, 198461, 198463, 198469]

private theorem segment72_9_eq : primesIn 198277 198477 = segment72_9 := by decide +kernel

private def segment72_10 : List ℕ := [198479, 198491, 198503, 198529, 198533, 198553, 198571, 198589, 198593, 198599, 198613, 198623, 198637, 198641, 198647, 198659, 198673]

private theorem segment72_10_eq : primesIn 198477 198677 = segment72_10 := by decide +kernel

private def segment72_11 : List ℕ := [198689, 198701, 198719, 198733, 198761, 198769, 198811, 198817, 198823, 198827, 198829, 198833, 198839, 198841, 198851, 198859]

private theorem segment72_11_eq : primesIn 198677 198877 = segment72_11 := by decide +kernel

private def segment72_12 : List ℕ := [198899, 198901, 198929, 198937, 198941, 198943, 198953, 198959, 198967, 198971, 198977, 198997]

private theorem segment72_12_eq : primesIn 198877 199021 = segment72_12 := by decide +kernel

private def primes72_12 : List ℕ := segment72_12

private theorem primes72_12_eq : primesIn 198877 199021 = primes72_12 :=
  segment72_12_eq

private def primes72_11 : List ℕ := segment72_11 ++ primes72_12

private theorem primes72_11_eq : primesIn 198677 199021 = primes72_11 := by
  unfold primes72_11
  exact primesIn_join_checked (a := 198677) (b := 198877) (c := 199021)
    (xs := segment72_11) (ys := primes72_12) (by decide) (by decide)
    segment72_11_eq primes72_12_eq

private def primes72_10 : List ℕ := segment72_10 ++ primes72_11

private theorem primes72_10_eq : primesIn 198477 199021 = primes72_10 := by
  unfold primes72_10
  exact primesIn_join_checked (a := 198477) (b := 198677) (c := 199021)
    (xs := segment72_10) (ys := primes72_11) (by decide) (by decide)
    segment72_10_eq primes72_11_eq

private def primes72_9 : List ℕ := segment72_9 ++ primes72_10

private theorem primes72_9_eq : primesIn 198277 199021 = primes72_9 := by
  unfold primes72_9
  exact primesIn_join_checked (a := 198277) (b := 198477) (c := 199021)
    (xs := segment72_9) (ys := primes72_10) (by decide) (by decide)
    segment72_9_eq primes72_10_eq

private def primes72_8 : List ℕ := segment72_8 ++ primes72_9

private theorem primes72_8_eq : primesIn 198077 199021 = primes72_8 := by
  unfold primes72_8
  exact primesIn_join_checked (a := 198077) (b := 198277) (c := 199021)
    (xs := segment72_8) (ys := primes72_9) (by decide) (by decide)
    segment72_8_eq primes72_9_eq

private def primes72_7 : List ℕ := segment72_7 ++ primes72_8

private theorem primes72_7_eq : primesIn 197877 199021 = primes72_7 := by
  unfold primes72_7
  exact primesIn_join_checked (a := 197877) (b := 198077) (c := 199021)
    (xs := segment72_7) (ys := primes72_8) (by decide) (by decide)
    segment72_7_eq primes72_8_eq

private def primes72_6 : List ℕ := segment72_6 ++ primes72_7

private theorem primes72_6_eq : primesIn 197677 199021 = primes72_6 := by
  unfold primes72_6
  exact primesIn_join_checked (a := 197677) (b := 197877) (c := 199021)
    (xs := segment72_6) (ys := primes72_7) (by decide) (by decide)
    segment72_6_eq primes72_7_eq

private def primes72_5 : List ℕ := segment72_5 ++ primes72_6

private theorem primes72_5_eq : primesIn 197477 199021 = primes72_5 := by
  unfold primes72_5
  exact primesIn_join_checked (a := 197477) (b := 197677) (c := 199021)
    (xs := segment72_5) (ys := primes72_6) (by decide) (by decide)
    segment72_5_eq primes72_6_eq

private def primes72_4 : List ℕ := segment72_4 ++ primes72_5

private theorem primes72_4_eq : primesIn 197277 199021 = primes72_4 := by
  unfold primes72_4
  exact primesIn_join_checked (a := 197277) (b := 197477) (c := 199021)
    (xs := segment72_4) (ys := primes72_5) (by decide) (by decide)
    segment72_4_eq primes72_5_eq

private def primes72_3 : List ℕ := segment72_3 ++ primes72_4

private theorem primes72_3_eq : primesIn 197077 199021 = primes72_3 := by
  unfold primes72_3
  exact primesIn_join_checked (a := 197077) (b := 197277) (c := 199021)
    (xs := segment72_3) (ys := primes72_4) (by decide) (by decide)
    segment72_3_eq primes72_4_eq

private def primes72_2 : List ℕ := segment72_2 ++ primes72_3

private theorem primes72_2_eq : primesIn 196877 199021 = primes72_2 := by
  unfold primes72_2
  exact primesIn_join_checked (a := 196877) (b := 197077) (c := 199021)
    (xs := segment72_2) (ys := primes72_3) (by decide) (by decide)
    segment72_2_eq primes72_3_eq

private def primes72_1 : List ℕ := segment72_1 ++ primes72_2

private theorem primes72_1_eq : primesIn 196677 199021 = primes72_1 := by
  unfold primes72_1
  exact primesIn_join_checked (a := 196677) (b := 196877) (c := 199021)
    (xs := segment72_1) (ys := primes72_2) (by decide) (by decide)
    segment72_1_eq primes72_2_eq

private def primes72_0 : List ℕ := segment72_0 ++ primes72_1

private theorem primes72_0_eq : primesIn 196477 199021 = primes72_0 := by
  unfold primes72_0
  exact primesIn_join_checked (a := 196477) (b := 196677) (c := 199021)
    (xs := segment72_0) (ys := primes72_1) (by decide) (by decide)
    segment72_0_eq primes72_1_eq

private def lengths72 : List ℕ := [1, 2, 2, 3, 1, 2, 1, 1, 1, 3, 2, 4, 1, 1, 2, 1, 1, 2, 1, 3, 2, 2, 1, 4, 2, 2, 3, 1, 2, 2, 2, 2, 1, 2, 5, 3, 1, 3, 6, 2, 1, 1, 1, 1, 1, 1, 1, 3, 3, 1, 3, 4, 2, 1, 5, 2, 2, 3, 1, 3, 6, 2, 1, 2, 4, 1, 1, 1, 2, 2, 2, 4, 2, 1, 2, 3, 1, 2, 2, 3, 4, 1, 1, 2, 1, 1, 3, 2, 3, 1, 1, 1, 1, 1, 1, 2, 10, 2, 9, 1]

theorem clusterBlock72 :
    VerifiedClusterBlock ⟨7000, 196477, some 196459⟩ ⟨7100, 199021, some 198997⟩ := by
  refine ⟨primes72_0, lengths72, primes72_0_eq, ?_, by decide +kernel⟩
  exact (encodedLengths_eq 7000 100 (by decide) (by decide +kernel)).trans (by decide +kernel)

private def segment73_0 : List ℕ := [199021, 199033, 199037, 199039, 199049, 199081, 199103, 199109, 199151, 199153, 199181, 199193, 199207, 199211]

private theorem segment73_0_eq : primesIn 199021 199221 = segment73_0 := by decide +kernel

private def segment73_1 : List ℕ := [199247, 199261, 199267, 199289, 199313, 199321, 199337, 199343, 199357, 199373, 199379, 199399, 199403, 199411, 199417]

private theorem segment73_1_eq : primesIn 199221 199421 = segment73_1 := by decide +kernel

private def segment73_2 : List ℕ := [199429, 199447, 199453, 199457, 199483, 199487, 199489, 199499, 199501, 199523, 199559, 199567, 199583, 199601, 199603]

private theorem segment73_2_eq : primesIn 199421 199621 = segment73_2 := by decide +kernel

private def segment73_3 : List ℕ := [199621, 199637, 199657, 199669, 199673, 199679, 199687, 199697, 199721, 199729, 199739, 199741, 199751, 199753, 199777, 199783, 199799, 199807, 199811, 199813, 199819]

private theorem segment73_3_eq : primesIn 199621 199821 = segment73_3 := by decide +kernel

private def segment73_4 : List ℕ := [199831, 199853, 199873, 199877, 199889, 199909, 199921, 199931, 199933, 199961, 199967, 199999, 200003, 200009, 200017]

private theorem segment73_4_eq : primesIn 199821 200021 = segment73_4 := by decide +kernel

private def segment73_5 : List ℕ := [200023, 200029, 200033, 200041, 200063, 200087, 200117, 200131, 200153, 200159, 200171, 200177, 200183, 200191, 200201]

private theorem segment73_5_eq : primesIn 200021 200221 = segment73_5 := by decide +kernel

private def segment73_6 : List ℕ := [200227, 200231, 200237, 200257, 200273, 200293, 200297, 200323, 200329, 200341, 200351, 200357, 200363, 200371, 200381, 200383, 200401, 200407]

private theorem segment73_6_eq : primesIn 200221 200421 = segment73_6 := by decide +kernel

private def segment73_7 : List ℕ := [200437, 200443, 200461, 200467, 200483, 200513, 200569, 200573, 200579, 200587, 200591, 200597, 200609]

private theorem segment73_7_eq : primesIn 200421 200621 = segment73_7 := by decide +kernel

private def segment73_8 : List ℕ := [200639, 200657, 200671, 200689, 200699, 200713, 200723, 200731, 200771, 200779, 200789, 200797, 200807]

private theorem segment73_8_eq : primesIn 200621 200821 = segment73_8 := by decide +kernel

private def segment73_9 : List ℕ := [200843, 200861, 200867, 200869, 200881, 200891, 200899, 200903, 200909, 200927, 200929, 200971, 200983, 200987, 200989, 201007, 201011]

private theorem segment73_9_eq : primesIn 200821 201021 = segment73_9 := by decide +kernel

private def segment73_10 : List ℕ := [201031, 201037, 201049, 201073, 201101, 201107, 201119, 201121, 201139, 201151, 201163, 201167, 201193, 201203, 201209, 201211]

private theorem segment73_10_eq : primesIn 201021 201221 = segment73_10 := by decide +kernel

private def segment73_11 : List ℕ := [201233, 201247, 201251, 201281, 201287, 201307, 201329, 201337, 201359, 201389, 201401, 201403, 201413]

private theorem segment73_11_eq : primesIn 201221 201421 = segment73_11 := by decide +kernel

private def segment73_12 : List ℕ := [201437, 201449, 201451, 201473, 201491, 201493, 201497, 201499, 201511, 201517, 201547, 201557, 201577, 201581, 201589, 201599, 201611]

private theorem segment73_12_eq : primesIn 201421 201621 = segment73_12 := by decide +kernel

private def segment73_13 : List ℕ := [201623, 201629, 201653, 201661, 201667, 201673, 201683, 201701, 201709, 201731, 201743]

private theorem segment73_13_eq : primesIn 201621 201757 = segment73_13 := by decide +kernel

private def primes73_13 : List ℕ := segment73_13

private theorem primes73_13_eq : primesIn 201621 201757 = primes73_13 :=
  segment73_13_eq

private def primes73_12 : List ℕ := segment73_12 ++ primes73_13

private theorem primes73_12_eq : primesIn 201421 201757 = primes73_12 := by
  unfold primes73_12
  exact primesIn_join_checked (a := 201421) (b := 201621) (c := 201757)
    (xs := segment73_12) (ys := primes73_13) (by decide) (by decide)
    segment73_12_eq primes73_13_eq

private def primes73_11 : List ℕ := segment73_11 ++ primes73_12

private theorem primes73_11_eq : primesIn 201221 201757 = primes73_11 := by
  unfold primes73_11
  exact primesIn_join_checked (a := 201221) (b := 201421) (c := 201757)
    (xs := segment73_11) (ys := primes73_12) (by decide) (by decide)
    segment73_11_eq primes73_12_eq

private def primes73_10 : List ℕ := segment73_10 ++ primes73_11

private theorem primes73_10_eq : primesIn 201021 201757 = primes73_10 := by
  unfold primes73_10
  exact primesIn_join_checked (a := 201021) (b := 201221) (c := 201757)
    (xs := segment73_10) (ys := primes73_11) (by decide) (by decide)
    segment73_10_eq primes73_11_eq

private def primes73_9 : List ℕ := segment73_9 ++ primes73_10

private theorem primes73_9_eq : primesIn 200821 201757 = primes73_9 := by
  unfold primes73_9
  exact primesIn_join_checked (a := 200821) (b := 201021) (c := 201757)
    (xs := segment73_9) (ys := primes73_10) (by decide) (by decide)
    segment73_9_eq primes73_10_eq

private def primes73_8 : List ℕ := segment73_8 ++ primes73_9

private theorem primes73_8_eq : primesIn 200621 201757 = primes73_8 := by
  unfold primes73_8
  exact primesIn_join_checked (a := 200621) (b := 200821) (c := 201757)
    (xs := segment73_8) (ys := primes73_9) (by decide) (by decide)
    segment73_8_eq primes73_9_eq

private def primes73_7 : List ℕ := segment73_7 ++ primes73_8

private theorem primes73_7_eq : primesIn 200421 201757 = primes73_7 := by
  unfold primes73_7
  exact primesIn_join_checked (a := 200421) (b := 200621) (c := 201757)
    (xs := segment73_7) (ys := primes73_8) (by decide) (by decide)
    segment73_7_eq primes73_8_eq

private def primes73_6 : List ℕ := segment73_6 ++ primes73_7

private theorem primes73_6_eq : primesIn 200221 201757 = primes73_6 := by
  unfold primes73_6
  exact primesIn_join_checked (a := 200221) (b := 200421) (c := 201757)
    (xs := segment73_6) (ys := primes73_7) (by decide) (by decide)
    segment73_6_eq primes73_7_eq

private def primes73_5 : List ℕ := segment73_5 ++ primes73_6

private theorem primes73_5_eq : primesIn 200021 201757 = primes73_5 := by
  unfold primes73_5
  exact primesIn_join_checked (a := 200021) (b := 200221) (c := 201757)
    (xs := segment73_5) (ys := primes73_6) (by decide) (by decide)
    segment73_5_eq primes73_6_eq

private def primes73_4 : List ℕ := segment73_4 ++ primes73_5

private theorem primes73_4_eq : primesIn 199821 201757 = primes73_4 := by
  unfold primes73_4
  exact primesIn_join_checked (a := 199821) (b := 200021) (c := 201757)
    (xs := segment73_4) (ys := primes73_5) (by decide) (by decide)
    segment73_4_eq primes73_5_eq

private def primes73_3 : List ℕ := segment73_3 ++ primes73_4

private theorem primes73_3_eq : primesIn 199621 201757 = primes73_3 := by
  unfold primes73_3
  exact primesIn_join_checked (a := 199621) (b := 199821) (c := 201757)
    (xs := segment73_3) (ys := primes73_4) (by decide) (by decide)
    segment73_3_eq primes73_4_eq

private def primes73_2 : List ℕ := segment73_2 ++ primes73_3

private theorem primes73_2_eq : primesIn 199421 201757 = primes73_2 := by
  unfold primes73_2
  exact primesIn_join_checked (a := 199421) (b := 199621) (c := 201757)
    (xs := segment73_2) (ys := primes73_3) (by decide) (by decide)
    segment73_2_eq primes73_3_eq

private def primes73_1 : List ℕ := segment73_1 ++ primes73_2

private theorem primes73_1_eq : primesIn 199221 201757 = primes73_1 := by
  unfold primes73_1
  exact primesIn_join_checked (a := 199221) (b := 199421) (c := 201757)
    (xs := segment73_1) (ys := primes73_2) (by decide) (by decide)
    segment73_1_eq primes73_2_eq

private def primes73_0 : List ℕ := segment73_0 ++ primes73_1

private theorem primes73_0_eq : primesIn 199021 201757 = primes73_0 := by
  unfold primes73_0
  exact primesIn_join_checked (a := 199021) (b := 199221) (c := 201757)
    (xs := segment73_0) (ys := primes73_1) (by decide) (by decide)
    segment73_0_eq primes73_1_eq

private def lengths73 : List ℕ := [1, 4, 1, 2, 2, 1, 1, 2, 1, 2, 1, 2, 2, 1, 2, 4, 1, 3, 5, 1, 2, 1, 2, 1, 1, 1, 5, 6, 2, 5, 1, 1, 2, 1, 1, 3, 2, 8, 1, 1, 1, 1, 2, 5, 3, 1, 1, 2, 2, 7, 2, 2, 2, 1, 1, 6, 1, 1, 1, 1, 2, 3, 5, 1, 3, 5, 2, 1, 3, 2, 2, 1, 1, 2, 2, 1, 1, 2, 4, 1, 2, 2, 1, 2, 1, 1, 3, 1, 2, 1, 4, 2, 2, 4, 1, 2, 5, 2, 1, 1]

theorem clusterBlock73 :
    VerifiedClusterBlock ⟨7100, 199021, some 198997⟩ ⟨7200, 201757, some 201743⟩ := by
  refine ⟨primes73_0, lengths73, primes73_0_eq, ?_, by decide +kernel⟩
  exact (encodedLengths_eq 7100 100 (by decide) (by decide +kernel)).trans (by decide +kernel)

private def segment74_0 : List ℕ := [201757, 201767, 201769, 201781, 201787, 201791, 201797, 201809, 201821, 201823, 201827, 201829, 201833, 201847, 201881, 201889, 201893, 201907, 201911, 201919, 201923, 201937, 201947, 201953]

private theorem segment74_0_eq : primesIn 201757 201957 = segment74_0 := by decide +kernel

private def segment74_1 : List ℕ := [201961, 201973, 201979, 201997, 202001, 202021, 202031, 202049, 202061, 202063, 202067, 202087, 202099, 202109, 202121, 202127, 202129]

private theorem segment74_1_eq : primesIn 201957 202157 = segment74_1 := by decide +kernel

private def segment74_2 : List ℕ := [202183, 202187, 202201, 202219, 202231, 202243, 202277, 202289, 202291, 202309, 202327, 202339, 202343]

private theorem segment74_2_eq : primesIn 202157 202357 = segment74_2 := by decide +kernel

private def segment74_3 : List ℕ := [202357, 202361, 202381, 202387, 202393, 202403, 202409, 202441, 202471, 202481, 202493, 202519, 202529, 202549]

private theorem segment74_3_eq : primesIn 202357 202557 = segment74_3 := by decide +kernel

private def segment74_4 : List ℕ := [202567, 202577, 202591, 202613, 202621, 202627, 202637, 202639, 202661, 202667, 202679, 202693, 202717, 202729, 202733, 202747, 202751, 202753]

private theorem segment74_4_eq : primesIn 202557 202757 = segment74_4 := by decide +kernel

private def segment74_5 : List ℕ := [202757, 202777, 202799, 202817, 202823, 202841, 202859, 202877, 202879, 202889, 202907, 202921, 202931, 202933, 202949]

private theorem segment74_5_eq : primesIn 202757 202957 = segment74_5 := by decide +kernel

private def segment74_6 : List ℕ := [202967, 202973, 202981, 202987, 202999, 203011, 203017, 203023, 203039, 203051, 203057, 203117, 203141]

private theorem segment74_6_eq : primesIn 202957 203157 = segment74_6 := by decide +kernel

private def segment74_7 : List ℕ := [203173, 203183, 203207, 203209, 203213, 203221, 203227, 203233, 203249, 203279, 203293, 203309, 203311, 203317, 203321, 203323, 203339, 203341, 203351, 203353]

private theorem segment74_7_eq : primesIn 203157 203357 = segment74_7 := by decide +kernel

private def segment74_8 : List ℕ := [203363, 203381, 203383, 203387, 203393, 203417, 203419, 203429, 203431, 203449, 203459, 203461, 203531, 203549]

private theorem segment74_8_eq : primesIn 203357 203557 = segment74_8 := by decide +kernel

private def segment74_9 : List ℕ := [203563, 203569, 203579, 203591, 203617, 203627, 203641, 203653, 203657, 203659, 203663, 203669, 203713]

private theorem segment74_9_eq : primesIn 203557 203757 = segment74_9 := by decide +kernel

private def segment74_10 : List ℕ := [203761, 203767, 203771, 203773, 203789, 203807, 203809, 203821, 203843, 203857, 203869, 203873, 203897, 203909, 203911, 203921, 203947, 203953]

private theorem segment74_10_eq : primesIn 203757 203957 = segment74_10 := by decide +kernel

private def segment74_11 : List ℕ := [203969, 203971, 203977, 203989, 203999, 204007, 204013, 204019, 204023, 204047, 204059, 204067, 204101, 204107, 204133, 204137, 204143, 204151]

private theorem segment74_11_eq : primesIn 203957 204157 = segment74_11 := by decide +kernel

private def segment74_12 : List ℕ := [204161, 204163, 204173, 204233, 204251, 204299, 204301, 204311, 204319, 204329, 204331, 204353]

private theorem segment74_12_eq : primesIn 204157 204357 = segment74_12 := by decide +kernel

private def segment74_13 : List ℕ := [204359, 204361, 204367, 204371, 204377, 204397, 204427, 204431, 204437, 204439, 204443, 204461, 204481, 204487]

private theorem segment74_13_eq : primesIn 204357 204509 = segment74_13 := by decide +kernel

private def primes74_13 : List ℕ := segment74_13

private theorem primes74_13_eq : primesIn 204357 204509 = primes74_13 :=
  segment74_13_eq

private def primes74_12 : List ℕ := segment74_12 ++ primes74_13

private theorem primes74_12_eq : primesIn 204157 204509 = primes74_12 := by
  unfold primes74_12
  exact primesIn_join_checked (a := 204157) (b := 204357) (c := 204509)
    (xs := segment74_12) (ys := primes74_13) (by decide) (by decide)
    segment74_12_eq primes74_13_eq

private def primes74_11 : List ℕ := segment74_11 ++ primes74_12

private theorem primes74_11_eq : primesIn 203957 204509 = primes74_11 := by
  unfold primes74_11
  exact primesIn_join_checked (a := 203957) (b := 204157) (c := 204509)
    (xs := segment74_11) (ys := primes74_12) (by decide) (by decide)
    segment74_11_eq primes74_12_eq

private def primes74_10 : List ℕ := segment74_10 ++ primes74_11

private theorem primes74_10_eq : primesIn 203757 204509 = primes74_10 := by
  unfold primes74_10
  exact primesIn_join_checked (a := 203757) (b := 203957) (c := 204509)
    (xs := segment74_10) (ys := primes74_11) (by decide) (by decide)
    segment74_10_eq primes74_11_eq

private def primes74_9 : List ℕ := segment74_9 ++ primes74_10

private theorem primes74_9_eq : primesIn 203557 204509 = primes74_9 := by
  unfold primes74_9
  exact primesIn_join_checked (a := 203557) (b := 203757) (c := 204509)
    (xs := segment74_9) (ys := primes74_10) (by decide) (by decide)
    segment74_9_eq primes74_10_eq

private def primes74_8 : List ℕ := segment74_8 ++ primes74_9

private theorem primes74_8_eq : primesIn 203357 204509 = primes74_8 := by
  unfold primes74_8
  exact primesIn_join_checked (a := 203357) (b := 203557) (c := 204509)
    (xs := segment74_8) (ys := primes74_9) (by decide) (by decide)
    segment74_8_eq primes74_9_eq

private def primes74_7 : List ℕ := segment74_7 ++ primes74_8

private theorem primes74_7_eq : primesIn 203157 204509 = primes74_7 := by
  unfold primes74_7
  exact primesIn_join_checked (a := 203157) (b := 203357) (c := 204509)
    (xs := segment74_7) (ys := primes74_8) (by decide) (by decide)
    segment74_7_eq primes74_8_eq

private def primes74_6 : List ℕ := segment74_6 ++ primes74_7

private theorem primes74_6_eq : primesIn 202957 204509 = primes74_6 := by
  unfold primes74_6
  exact primesIn_join_checked (a := 202957) (b := 203157) (c := 204509)
    (xs := segment74_6) (ys := primes74_7) (by decide) (by decide)
    segment74_6_eq primes74_7_eq

private def primes74_5 : List ℕ := segment74_5 ++ primes74_6

private theorem primes74_5_eq : primesIn 202757 204509 = primes74_5 := by
  unfold primes74_5
  exact primesIn_join_checked (a := 202757) (b := 202957) (c := 204509)
    (xs := segment74_5) (ys := primes74_6) (by decide) (by decide)
    segment74_5_eq primes74_6_eq

private def primes74_4 : List ℕ := segment74_4 ++ primes74_5

private theorem primes74_4_eq : primesIn 202557 204509 = primes74_4 := by
  unfold primes74_4
  exact primesIn_join_checked (a := 202557) (b := 202757) (c := 204509)
    (xs := segment74_4) (ys := primes74_5) (by decide) (by decide)
    segment74_4_eq primes74_5_eq

private def primes74_3 : List ℕ := segment74_3 ++ primes74_4

private theorem primes74_3_eq : primesIn 202357 204509 = primes74_3 := by
  unfold primes74_3
  exact primesIn_join_checked (a := 202357) (b := 202557) (c := 204509)
    (xs := segment74_3) (ys := primes74_4) (by decide) (by decide)
    segment74_3_eq primes74_4_eq

private def primes74_2 : List ℕ := segment74_2 ++ primes74_3

private theorem primes74_2_eq : primesIn 202157 204509 = primes74_2 := by
  unfold primes74_2
  exact primesIn_join_checked (a := 202157) (b := 202357) (c := 204509)
    (xs := segment74_2) (ys := primes74_3) (by decide) (by decide)
    segment74_2_eq primes74_3_eq

private def primes74_1 : List ℕ := segment74_1 ++ primes74_2

private theorem primes74_1_eq : primesIn 201957 204509 = primes74_1 := by
  unfold primes74_1
  exact primesIn_join_checked (a := 201957) (b := 202157) (c := 204509)
    (xs := segment74_1) (ys := primes74_2) (by decide) (by decide)
    segment74_1_eq primes74_2_eq

private def primes74_0 : List ℕ := segment74_0 ++ primes74_1

private theorem primes74_0_eq : primesIn 201757 204509 = primes74_0 := by
  unfold primes74_0
  exact primesIn_join_checked (a := 201757) (b := 201957) (c := 204509)
    (xs := segment74_0) (ys := primes74_1) (by decide) (by decide)
    segment74_0_eq primes74_1_eq

private def lengths74 : List ℕ := [3, 4, 1, 5, 1, 3, 4, 4, 2, 2, 2, 1, 3, 1, 2, 3, 2, 1, 1, 1, 1, 1, 2, 1, 1, 2, 2, 5, 1, 2, 1, 2, 1, 2, 1, 5, 2, 1, 1, 1, 2, 4, 1, 1, 2, 1, 1, 3, 1, 3, 1, 4, 1, 3, 1, 2, 1, 1, 2, 6, 1, 1, 1, 5, 5, 4, 4, 3, 1, 1, 3, 1, 2, 1, 5, 1, 4, 1, 2, 1, 1, 1, 2, 1, 3, 2, 3, 6, 1, 2, 2, 7, 1, 1, 6, 6, 1, 5, 1, 2]

theorem clusterBlock74 :
    VerifiedClusterBlock ⟨7200, 201757, some 201743⟩ ⟨7300, 204509, some 204487⟩ := by
  refine ⟨primes74_0, lengths74, primes74_0_eq, ?_, by decide +kernel⟩
  exact (encodedLengths_eq 7200 100 (by decide) (by decide +kernel)).trans (by decide +kernel)
