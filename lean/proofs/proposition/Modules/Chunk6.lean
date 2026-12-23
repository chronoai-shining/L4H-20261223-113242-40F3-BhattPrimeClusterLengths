import Blocks

private def segment30_0 : List ℕ := [79549, 79559, 79561, 79579, 79589, 79601, 79609, 79613, 79621, 79627, 79631, 79633, 79657, 79669, 79687, 79691, 79693, 79697, 79699]

private theorem segment30_0_eq : primesIn 79549 79749 = segment30_0 := by decide +kernel

private def segment30_1 : List ℕ := [79757, 79769, 79777, 79801, 79811, 79813, 79817, 79823, 79829, 79841, 79843, 79847, 79861, 79867, 79873, 79889, 79901, 79903, 79907, 79939, 79943]

private theorem segment30_1_eq : primesIn 79749 79949 = segment30_1 := by decide +kernel

private def segment30_2 : List ℕ := [79967, 79973, 79979, 79987, 79997, 79999, 80021, 80039, 80051, 80071, 80077, 80107, 80111, 80141, 80147]

private theorem segment30_2_eq : primesIn 79949 80149 = segment30_2 := by decide +kernel

private def segment30_3 : List ℕ := [80149, 80153, 80167, 80173, 80177, 80191, 80207, 80209, 80221, 80231, 80233, 80239, 80251, 80263, 80273, 80279, 80287, 80309, 80317, 80329, 80341, 80347]

private theorem segment30_3_eq : primesIn 80149 80349 = segment30_3 := by decide +kernel

private def segment30_4 : List ℕ := [80363, 80369, 80387, 80407, 80429, 80447, 80449, 80471, 80473, 80489, 80491, 80513, 80527, 80537]

private theorem segment30_4_eq : primesIn 80349 80549 = segment30_4 := by decide +kernel

private def segment30_5 : List ℕ := [80557, 80567, 80599, 80603, 80611, 80621, 80627, 80629, 80651, 80657, 80669, 80671, 80677, 80681, 80683, 80687, 80701, 80713, 80737, 80747]

private theorem segment30_5_eq : primesIn 80549 80749 = segment30_5 := by decide +kernel

private def segment30_6 : List ℕ := [80749, 80761, 80777, 80779, 80783, 80789, 80803, 80809, 80819, 80831, 80833, 80849, 80863, 80897, 80909, 80911, 80917, 80923, 80929, 80933]

private theorem segment30_6_eq : primesIn 80749 80949 = segment30_6 := by decide +kernel

private def segment30_7 : List ℕ := [80953, 80963, 80989, 81001, 81013, 81017, 81019, 81023, 81031, 81041, 81043, 81047, 81049, 81071, 81077, 81083, 81097, 81101, 81119, 81131]

private theorem segment30_7_eq : primesIn 80949 81149 = segment30_7 := by decide +kernel

private def segment30_8 : List ℕ := [81157, 81163, 81173, 81181, 81197, 81199, 81203, 81223, 81233, 81239, 81281, 81283, 81293, 81299, 81307, 81331, 81343]

private theorem segment30_8_eq : primesIn 81149 81349 = segment30_8 := by decide +kernel

private def segment30_9 : List ℕ := [81349, 81353, 81359, 81371, 81373, 81401, 81409, 81421, 81439, 81457, 81463, 81509, 81517, 81527, 81533, 81547]

private theorem segment30_9_eq : primesIn 81349 81549 = segment30_9 := by decide +kernel

private def segment30_10 : List ℕ := [81551, 81553, 81559, 81563, 81569, 81611, 81619, 81629, 81637, 81647, 81649, 81667, 81671, 81677, 81689, 81701, 81703, 81707, 81727, 81737]

private theorem segment30_10_eq : primesIn 81549 81749 = segment30_10 := by decide +kernel

private def segment30_11 : List ℕ := [81749, 81761, 81769, 81773, 81799, 81817, 81839, 81847, 81853, 81869, 81883, 81899, 81901, 81919, 81929, 81931, 81937, 81943]

private theorem segment30_11_eq : primesIn 81749 81949 = segment30_11 := by decide +kernel

private def segment30_12 : List ℕ := [81953, 81967, 81971, 81973, 82003, 82007, 82009, 82013, 82021, 82031, 82037, 82039, 82051, 82067, 82073, 82129, 82139, 82141]

private theorem segment30_12_eq : primesIn 81949 82149 = segment30_12 := by decide +kernel

private def segment30_13 : List ℕ := [82153, 82163, 82171, 82183, 82189, 82193, 82207, 82217, 82219, 82223, 82231, 82237, 82241, 82261, 82267, 82279, 82301, 82307]

private theorem segment30_13_eq : primesIn 82149 82339 = segment30_13 := by decide +kernel

private def primes30_13 : List ℕ := segment30_13

private theorem primes30_13_eq : primesIn 82149 82339 = primes30_13 :=
  segment30_13_eq

private def primes30_12 : List ℕ := segment30_12 ++ primes30_13

private theorem primes30_12_eq : primesIn 81949 82339 = primes30_12 := by
  unfold primes30_12
  exact primesIn_join_checked (a := 81949) (b := 82149) (c := 82339)
    (xs := segment30_12) (ys := primes30_13) (by decide) (by decide)
    segment30_12_eq primes30_13_eq

private def primes30_11 : List ℕ := segment30_11 ++ primes30_12

private theorem primes30_11_eq : primesIn 81749 82339 = primes30_11 := by
  unfold primes30_11
  exact primesIn_join_checked (a := 81749) (b := 81949) (c := 82339)
    (xs := segment30_11) (ys := primes30_12) (by decide) (by decide)
    segment30_11_eq primes30_12_eq

private def primes30_10 : List ℕ := segment30_10 ++ primes30_11

private theorem primes30_10_eq : primesIn 81549 82339 = primes30_10 := by
  unfold primes30_10
  exact primesIn_join_checked (a := 81549) (b := 81749) (c := 82339)
    (xs := segment30_10) (ys := primes30_11) (by decide) (by decide)
    segment30_10_eq primes30_11_eq

private def primes30_9 : List ℕ := segment30_9 ++ primes30_10

private theorem primes30_9_eq : primesIn 81349 82339 = primes30_9 := by
  unfold primes30_9
  exact primesIn_join_checked (a := 81349) (b := 81549) (c := 82339)
    (xs := segment30_9) (ys := primes30_10) (by decide) (by decide)
    segment30_9_eq primes30_10_eq

private def primes30_8 : List ℕ := segment30_8 ++ primes30_9

private theorem primes30_8_eq : primesIn 81149 82339 = primes30_8 := by
  unfold primes30_8
  exact primesIn_join_checked (a := 81149) (b := 81349) (c := 82339)
    (xs := segment30_8) (ys := primes30_9) (by decide) (by decide)
    segment30_8_eq primes30_9_eq

private def primes30_7 : List ℕ := segment30_7 ++ primes30_8

private theorem primes30_7_eq : primesIn 80949 82339 = primes30_7 := by
  unfold primes30_7
  exact primesIn_join_checked (a := 80949) (b := 81149) (c := 82339)
    (xs := segment30_7) (ys := primes30_8) (by decide) (by decide)
    segment30_7_eq primes30_8_eq

private def primes30_6 : List ℕ := segment30_6 ++ primes30_7

private theorem primes30_6_eq : primesIn 80749 82339 = primes30_6 := by
  unfold primes30_6
  exact primesIn_join_checked (a := 80749) (b := 80949) (c := 82339)
    (xs := segment30_6) (ys := primes30_7) (by decide) (by decide)
    segment30_6_eq primes30_7_eq

private def primes30_5 : List ℕ := segment30_5 ++ primes30_6

private theorem primes30_5_eq : primesIn 80549 82339 = primes30_5 := by
  unfold primes30_5
  exact primesIn_join_checked (a := 80549) (b := 80749) (c := 82339)
    (xs := segment30_5) (ys := primes30_6) (by decide) (by decide)
    segment30_5_eq primes30_6_eq

private def primes30_4 : List ℕ := segment30_4 ++ primes30_5

private theorem primes30_4_eq : primesIn 80349 82339 = primes30_4 := by
  unfold primes30_4
  exact primesIn_join_checked (a := 80349) (b := 80549) (c := 82339)
    (xs := segment30_4) (ys := primes30_5) (by decide) (by decide)
    segment30_4_eq primes30_5_eq

private def primes30_3 : List ℕ := segment30_3 ++ primes30_4

private theorem primes30_3_eq : primesIn 80149 82339 = primes30_3 := by
  unfold primes30_3
  exact primesIn_join_checked (a := 80149) (b := 80349) (c := 82339)
    (xs := segment30_3) (ys := primes30_4) (by decide) (by decide)
    segment30_3_eq primes30_4_eq

private def primes30_2 : List ℕ := segment30_2 ++ primes30_3

private theorem primes30_2_eq : primesIn 79949 82339 = primes30_2 := by
  unfold primes30_2
  exact primesIn_join_checked (a := 79949) (b := 80149) (c := 82339)
    (xs := segment30_2) (ys := primes30_3) (by decide) (by decide)
    segment30_2_eq primes30_3_eq

private def primes30_1 : List ℕ := segment30_1 ++ primes30_2

private theorem primes30_1_eq : primesIn 79749 82339 = primes30_1 := by
  unfold primes30_1
  exact primesIn_join_checked (a := 79749) (b := 79949) (c := 82339)
    (xs := segment30_1) (ys := primes30_2) (by decide) (by decide)
    segment30_1_eq primes30_2_eq

private def primes30_0 : List ℕ := segment30_0 ++ primes30_1

private theorem primes30_0_eq : primesIn 79549 82339 = primes30_0 := by
  unfold primes30_0
  exact primesIn_join_checked (a := 79549) (b := 79749) (c := 82339)
    (xs := segment30_0) (ys := primes30_1) (by decide) (by decide)
    segment30_0_eq primes30_1_eq

private def lengths30 : List ℕ := [3, 2, 7, 1, 1, 5, 1, 2, 6, 3, 3, 1, 3, 2, 6, 1, 1, 1, 2, 2, 4, 3, 1, 2, 4, 1, 4, 2, 1, 2, 2, 1, 1, 1, 2, 2, 2, 1, 2, 2, 6, 2, 6, 1, 1, 3, 1, 4, 3, 2, 1, 1, 1, 6, 2, 1, 1, 9, 3, 2, 1, 1, 4, 3, 3, 5, 1, 4, 2, 2, 1, 1, 2, 4, 6, 6, 3, 1, 3, 2, 1, 3, 1, 1, 3, 1, 1, 2, 6, 3, 8, 1, 2, 3, 3, 3, 7, 2, 1, 2]

theorem clusterBlock30 :
    VerifiedClusterBlock ⟨2800, 79549, some 79537⟩ ⟨2900, 82339, some 82307⟩ := by
  refine ⟨primes30_0, lengths30, primes30_0_eq, ?_, by decide +kernel⟩
  exact (encodedLengths_eq 2800 100 (by decide) (by decide +kernel)).trans (by decide +kernel)

private def segment31_0 : List ℕ := [82339, 82349, 82351, 82361, 82373, 82387, 82393, 82421, 82457, 82463, 82469, 82471, 82483, 82487, 82493, 82499, 82507, 82529, 82531]

private theorem segment31_0_eq : primesIn 82339 82539 = segment31_0 := by decide +kernel

private def segment31_1 : List ℕ := [82549, 82559, 82561, 82567, 82571, 82591, 82601, 82609, 82613, 82619, 82633, 82651, 82657, 82699, 82721, 82723, 82727, 82729]

private theorem segment31_1_eq : primesIn 82539 82739 = segment31_1 := by decide +kernel

private def segment31_2 : List ℕ := [82757, 82759, 82763, 82781, 82787, 82793, 82799, 82811, 82813, 82837, 82847, 82883, 82889, 82891, 82903, 82913]

private theorem segment31_2_eq : primesIn 82739 82939 = segment31_2 := by decide +kernel

private def segment31_3 : List ℕ := [82939, 82963, 82981, 82997, 83003, 83009, 83023, 83047, 83059, 83063, 83071, 83077, 83089, 83093, 83101, 83117, 83137]

private theorem segment31_3_eq : primesIn 82939 83139 = segment31_3 := by decide +kernel

private def segment31_4 : List ℕ := [83177, 83203, 83207, 83219, 83221, 83227, 83231, 83233, 83243, 83257, 83267, 83269, 83273, 83299, 83311]

private theorem segment31_4_eq : primesIn 83139 83339 = segment31_4 := by decide +kernel

private def segment31_5 : List ℕ := [83339, 83341, 83357, 83383, 83389, 83399, 83401, 83407, 83417, 83423, 83431, 83437, 83443, 83449, 83459, 83471, 83477, 83497, 83537]

private theorem segment31_5_eq : primesIn 83339 83539 = segment31_5 := by decide +kernel

private def segment31_6 : List ℕ := [83557, 83561, 83563, 83579, 83591, 83597, 83609, 83617, 83621, 83639, 83641, 83653, 83663, 83689, 83701, 83717, 83719, 83737]

private theorem segment31_6_eq : primesIn 83539 83739 = segment31_6 := by decide +kernel

private def segment31_7 : List ℕ := [83761, 83773, 83777, 83791, 83813, 83833, 83843, 83857, 83869, 83873, 83891, 83903, 83911, 83921, 83933]

private theorem segment31_7_eq : primesIn 83739 83939 = segment31_7 := by decide +kernel

private def segment31_8 : List ℕ := [83939, 83969, 83983, 83987, 84011, 84017, 84047, 84053, 84059, 84061, 84067, 84089, 84121, 84127, 84131, 84137]

private theorem segment31_8_eq : primesIn 83939 84139 = segment31_8 := by decide +kernel

private def segment31_9 : List ℕ := [84143, 84163, 84179, 84181, 84191, 84199, 84211, 84221, 84223, 84229, 84239, 84247, 84263, 84299, 84307, 84313, 84317, 84319]

private theorem segment31_9_eq : primesIn 84139 84339 = segment31_9 := by decide +kernel

private def segment31_10 : List ℕ := [84347, 84349, 84377, 84389, 84391, 84401, 84407, 84421, 84431, 84437, 84443, 84449, 84457, 84463, 84467, 84481, 84499, 84503, 84509, 84521, 84523, 84533]

private theorem segment31_10_eq : primesIn 84339 84539 = segment31_10 := by decide +kernel

private def segment31_11 : List ℕ := [84551, 84559, 84589, 84629, 84631, 84649, 84653, 84659, 84673, 84691, 84697, 84701, 84713, 84719, 84731, 84737]

private theorem segment31_11_eq : primesIn 84539 84739 = segment31_11 := by decide +kernel

private def segment31_12 : List ℕ := [84751, 84761, 84787, 84793, 84809, 84811, 84827, 84857, 84859, 84869, 84871, 84913, 84919]

private theorem segment31_12_eq : primesIn 84739 84939 = segment31_12 := by decide +kernel

private def segment31_13 : List ℕ := [84947, 84961, 84967, 84977, 84979, 84991, 85009, 85021, 85027, 85037, 85049, 85061]

private theorem segment31_13_eq : primesIn 84939 85081 = segment31_13 := by decide +kernel

private def primes31_13 : List ℕ := segment31_13

private theorem primes31_13_eq : primesIn 84939 85081 = primes31_13 :=
  segment31_13_eq

private def primes31_12 : List ℕ := segment31_12 ++ primes31_13

private theorem primes31_12_eq : primesIn 84739 85081 = primes31_12 := by
  unfold primes31_12
  exact primesIn_join_checked (a := 84739) (b := 84939) (c := 85081)
    (xs := segment31_12) (ys := primes31_13) (by decide) (by decide)
    segment31_12_eq primes31_13_eq

private def primes31_11 : List ℕ := segment31_11 ++ primes31_12

private theorem primes31_11_eq : primesIn 84539 85081 = primes31_11 := by
  unfold primes31_11
  exact primesIn_join_checked (a := 84539) (b := 84739) (c := 85081)
    (xs := segment31_11) (ys := primes31_12) (by decide) (by decide)
    segment31_11_eq primes31_12_eq

private def primes31_10 : List ℕ := segment31_10 ++ primes31_11

private theorem primes31_10_eq : primesIn 84339 85081 = primes31_10 := by
  unfold primes31_10
  exact primesIn_join_checked (a := 84339) (b := 84539) (c := 85081)
    (xs := segment31_10) (ys := primes31_11) (by decide) (by decide)
    segment31_10_eq primes31_11_eq

private def primes31_9 : List ℕ := segment31_9 ++ primes31_10

private theorem primes31_9_eq : primesIn 84139 85081 = primes31_9 := by
  unfold primes31_9
  exact primesIn_join_checked (a := 84139) (b := 84339) (c := 85081)
    (xs := segment31_9) (ys := primes31_10) (by decide) (by decide)
    segment31_9_eq primes31_10_eq

private def primes31_8 : List ℕ := segment31_8 ++ primes31_9

private theorem primes31_8_eq : primesIn 83939 85081 = primes31_8 := by
  unfold primes31_8
  exact primesIn_join_checked (a := 83939) (b := 84139) (c := 85081)
    (xs := segment31_8) (ys := primes31_9) (by decide) (by decide)
    segment31_8_eq primes31_9_eq

private def primes31_7 : List ℕ := segment31_7 ++ primes31_8

private theorem primes31_7_eq : primesIn 83739 85081 = primes31_7 := by
  unfold primes31_7
  exact primesIn_join_checked (a := 83739) (b := 83939) (c := 85081)
    (xs := segment31_7) (ys := primes31_8) (by decide) (by decide)
    segment31_7_eq primes31_8_eq

private def primes31_6 : List ℕ := segment31_6 ++ primes31_7

private theorem primes31_6_eq : primesIn 83539 85081 = primes31_6 := by
  unfold primes31_6
  exact primesIn_join_checked (a := 83539) (b := 83739) (c := 85081)
    (xs := segment31_6) (ys := primes31_7) (by decide) (by decide)
    segment31_6_eq primes31_7_eq

private def primes31_5 : List ℕ := segment31_5 ++ primes31_6

private theorem primes31_5_eq : primesIn 83339 85081 = primes31_5 := by
  unfold primes31_5
  exact primesIn_join_checked (a := 83339) (b := 83539) (c := 85081)
    (xs := segment31_5) (ys := primes31_6) (by decide) (by decide)
    segment31_5_eq primes31_6_eq

private def primes31_4 : List ℕ := segment31_4 ++ primes31_5

private theorem primes31_4_eq : primesIn 83139 85081 = primes31_4 := by
  unfold primes31_4
  exact primesIn_join_checked (a := 83139) (b := 83339) (c := 85081)
    (xs := segment31_4) (ys := primes31_5) (by decide) (by decide)
    segment31_4_eq primes31_5_eq

private def primes31_3 : List ℕ := segment31_3 ++ primes31_4

private theorem primes31_3_eq : primesIn 82939 85081 = primes31_3 := by
  unfold primes31_3
  exact primesIn_join_checked (a := 82939) (b := 83139) (c := 85081)
    (xs := segment31_3) (ys := primes31_4) (by decide) (by decide)
    segment31_3_eq primes31_4_eq

private def primes31_2 : List ℕ := segment31_2 ++ primes31_3

private theorem primes31_2_eq : primesIn 82739 85081 = primes31_2 := by
  unfold primes31_2
  exact primesIn_join_checked (a := 82739) (b := 82939) (c := 85081)
    (xs := segment31_2) (ys := primes31_3) (by decide) (by decide)
    segment31_2_eq primes31_3_eq

private def primes31_1 : List ℕ := segment31_1 ++ primes31_2

private theorem primes31_1_eq : primesIn 82539 85081 = primes31_1 := by
  unfold primes31_1
  exact primesIn_join_checked (a := 82539) (b := 82739) (c := 85081)
    (xs := segment31_1) (ys := primes31_2) (by decide) (by decide)
    segment31_1_eq primes31_2_eq

private def primes31_0 : List ℕ := segment31_0 ++ primes31_1

private theorem primes31_0_eq : primesIn 82339 85081 = primes31_0 := by
  unfold primes31_0
  exact primesIn_join_checked (a := 82339) (b := 82539) (c := 85081)
    (xs := segment31_0) (ys := primes31_1) (by decide) (by decide)
    segment31_0_eq primes31_1_eq

private def lengths31 : List ℕ := [4, 1, 2, 1, 4, 5, 2, 5, 5, 1, 2, 1, 4, 3, 4, 2, 2, 3, 2, 1, 1, 1, 3, 1, 1, 4, 3, 1, 1, 1, 2, 6, 4, 1, 1, 2, 1, 12, 2, 1, 1, 3, 1, 2, 3, 2, 2, 1, 1, 2, 1, 1, 2, 1, 1, 2, 1, 2, 1, 3, 2, 1, 2, 2, 5, 1, 5, 1, 4, 6, 1, 5, 2, 1, 4, 8, 1, 3, 3, 2, 1, 2, 3, 1, 3, 2, 2, 2, 2, 2, 1, 4, 2, 1, 4, 1, 1, 3, 1, 1]

theorem clusterBlock31 :
    VerifiedClusterBlock ⟨2900, 82339, some 82307⟩ ⟨3000, 85081, some 85061⟩ := by
  refine ⟨primes31_0, lengths31, primes31_0_eq, ?_, by decide +kernel⟩
  exact (encodedLengths_eq 2900 100 (by decide) (by decide +kernel)).trans (by decide +kernel)

private def segment32_0 : List ℕ := [85081, 85087, 85091, 85093, 85103, 85109, 85121, 85133, 85147, 85159, 85193, 85199, 85201, 85213, 85223, 85229, 85237, 85243, 85247, 85259]

private theorem segment32_0_eq : primesIn 85081 85281 = segment32_0 := by decide +kernel

private def segment32_1 : List ℕ := [85297, 85303, 85313, 85331, 85333, 85361, 85363, 85369, 85381, 85411, 85427, 85429, 85439, 85447, 85451, 85453, 85469]

private theorem segment32_1_eq : primesIn 85281 85481 = segment32_1 := by decide +kernel

private def segment32_2 : List ℕ := [85487, 85513, 85517, 85523, 85531, 85549, 85571, 85577, 85597, 85601, 85607, 85619, 85621, 85627, 85639, 85643, 85661, 85667, 85669]

private theorem segment32_2_eq : primesIn 85481 85681 = segment32_2 := by decide +kernel

private def segment32_3 : List ℕ := [85691, 85703, 85711, 85717, 85733, 85751, 85781, 85793, 85817, 85819, 85829, 85831, 85837, 85843, 85847, 85853]

private theorem segment32_3_eq : primesIn 85681 85881 = segment32_3 := by decide +kernel

private def segment32_4 : List ℕ := [85889, 85903, 85909, 85931, 85933, 85991, 85999, 86011, 86017, 86027, 86029, 86069, 86077]

private theorem segment32_4_eq : primesIn 85881 86081 = segment32_4 := by decide +kernel

private def segment32_5 : List ℕ := [86083, 86111, 86113, 86117, 86131, 86137, 86143, 86161, 86171, 86179, 86183, 86197, 86201, 86209, 86239, 86243, 86249, 86257, 86263, 86269]

private theorem segment32_5_eq : primesIn 86081 86281 = segment32_5 := by decide +kernel

private def segment32_6 : List ℕ := [86287, 86291, 86293, 86297, 86311, 86323, 86341, 86351, 86353, 86357, 86369, 86371, 86381, 86389, 86399, 86413, 86423, 86441, 86453, 86461, 86467, 86477]

private theorem segment32_6_eq : primesIn 86281 86481 = segment32_6 := by decide +kernel

private def segment32_7 : List ℕ := [86491, 86501, 86509, 86531, 86533, 86539, 86561, 86573, 86579, 86587, 86599, 86627, 86629, 86677]

private theorem segment32_7_eq : primesIn 86481 86681 = segment32_7 := by decide +kernel

private def segment32_8 : List ℕ := [86689, 86693, 86711, 86719, 86729, 86743, 86753, 86767, 86771, 86783, 86813, 86837, 86843, 86851, 86857, 86861, 86869]

private theorem segment32_8_eq : primesIn 86681 86881 = segment32_8 := by decide +kernel

private def segment32_9 : List ℕ := [86923, 86927, 86929, 86939, 86951, 86959, 86969, 86981, 86993, 87011, 87013, 87037, 87041, 87049, 87071]

private theorem segment32_9_eq : primesIn 86881 87081 = segment32_9 := by decide +kernel

private def segment32_10 : List ℕ := [87083, 87103, 87107, 87119, 87121, 87133, 87149, 87151, 87179, 87181, 87187, 87211, 87221, 87223, 87251, 87253, 87257, 87277]

private theorem segment32_10_eq : primesIn 87081 87281 = segment32_10 := by decide +kernel

private def segment32_11 : List ℕ := [87281, 87293, 87299, 87313, 87317, 87323, 87337, 87359, 87383, 87403, 87407, 87421, 87427, 87433, 87443, 87473]

private theorem segment32_11_eq : primesIn 87281 87481 = segment32_11 := by decide +kernel

private def segment32_12 : List ℕ := [87481, 87491, 87509, 87511, 87517, 87523, 87539, 87541, 87547, 87553, 87557, 87559, 87583, 87587, 87589, 87613, 87623, 87629, 87631, 87641, 87643, 87649, 87671, 87679]

private theorem segment32_12_eq : primesIn 87481 87681 = segment32_12 := by decide +kernel

private def segment32_13 : List ℕ := [87683, 87691, 87697, 87701, 87719, 87721, 87739, 87743, 87751, 87767, 87793, 87797, 87803, 87811, 87833, 87853, 87869, 87877]

private theorem segment32_13_eq : primesIn 87681 87881 = segment32_13 := by decide +kernel

private def segment32_14 : List ℕ := [87881, 87887, 87911, 87917]

private theorem segment32_14_eq : primesIn 87881 87931 = segment32_14 := by decide +kernel

private def primes32_14 : List ℕ := segment32_14

private theorem primes32_14_eq : primesIn 87881 87931 = primes32_14 :=
  segment32_14_eq

private def primes32_13 : List ℕ := segment32_13 ++ primes32_14

private theorem primes32_13_eq : primesIn 87681 87931 = primes32_13 := by
  unfold primes32_13
  exact primesIn_join_checked (a := 87681) (b := 87881) (c := 87931)
    (xs := segment32_13) (ys := primes32_14) (by decide) (by decide)
    segment32_13_eq primes32_14_eq

private def primes32_12 : List ℕ := segment32_12 ++ primes32_13

private theorem primes32_12_eq : primesIn 87481 87931 = primes32_12 := by
  unfold primes32_12
  exact primesIn_join_checked (a := 87481) (b := 87681) (c := 87931)
    (xs := segment32_12) (ys := primes32_13) (by decide) (by decide)
    segment32_12_eq primes32_13_eq

private def primes32_11 : List ℕ := segment32_11 ++ primes32_12

private theorem primes32_11_eq : primesIn 87281 87931 = primes32_11 := by
  unfold primes32_11
  exact primesIn_join_checked (a := 87281) (b := 87481) (c := 87931)
    (xs := segment32_11) (ys := primes32_12) (by decide) (by decide)
    segment32_11_eq primes32_12_eq

private def primes32_10 : List ℕ := segment32_10 ++ primes32_11

private theorem primes32_10_eq : primesIn 87081 87931 = primes32_10 := by
  unfold primes32_10
  exact primesIn_join_checked (a := 87081) (b := 87281) (c := 87931)
    (xs := segment32_10) (ys := primes32_11) (by decide) (by decide)
    segment32_10_eq primes32_11_eq

private def primes32_9 : List ℕ := segment32_9 ++ primes32_10

private theorem primes32_9_eq : primesIn 86881 87931 = primes32_9 := by
  unfold primes32_9
  exact primesIn_join_checked (a := 86881) (b := 87081) (c := 87931)
    (xs := segment32_9) (ys := primes32_10) (by decide) (by decide)
    segment32_9_eq primes32_10_eq

private def primes32_8 : List ℕ := segment32_8 ++ primes32_9

private theorem primes32_8_eq : primesIn 86681 87931 = primes32_8 := by
  unfold primes32_8
  exact primesIn_join_checked (a := 86681) (b := 86881) (c := 87931)
    (xs := segment32_8) (ys := primes32_9) (by decide) (by decide)
    segment32_8_eq primes32_9_eq

private def primes32_7 : List ℕ := segment32_7 ++ primes32_8

private theorem primes32_7_eq : primesIn 86481 87931 = primes32_7 := by
  unfold primes32_7
  exact primesIn_join_checked (a := 86481) (b := 86681) (c := 87931)
    (xs := segment32_7) (ys := primes32_8) (by decide) (by decide)
    segment32_7_eq primes32_8_eq

private def primes32_6 : List ℕ := segment32_6 ++ primes32_7

private theorem primes32_6_eq : primesIn 86281 87931 = primes32_6 := by
  unfold primes32_6
  exact primesIn_join_checked (a := 86281) (b := 86481) (c := 87931)
    (xs := segment32_6) (ys := primes32_7) (by decide) (by decide)
    segment32_6_eq primes32_7_eq

private def primes32_5 : List ℕ := segment32_5 ++ primes32_6

private theorem primes32_5_eq : primesIn 86081 87931 = primes32_5 := by
  unfold primes32_5
  exact primesIn_join_checked (a := 86081) (b := 86281) (c := 87931)
    (xs := segment32_5) (ys := primes32_6) (by decide) (by decide)
    segment32_5_eq primes32_6_eq

private def primes32_4 : List ℕ := segment32_4 ++ primes32_5

private theorem primes32_4_eq : primesIn 85881 87931 = primes32_4 := by
  unfold primes32_4
  exact primesIn_join_checked (a := 85881) (b := 86081) (c := 87931)
    (xs := segment32_4) (ys := primes32_5) (by decide) (by decide)
    segment32_4_eq primes32_5_eq

private def primes32_3 : List ℕ := segment32_3 ++ primes32_4

private theorem primes32_3_eq : primesIn 85681 87931 = primes32_3 := by
  unfold primes32_3
  exact primesIn_join_checked (a := 85681) (b := 85881) (c := 87931)
    (xs := segment32_3) (ys := primes32_4) (by decide) (by decide)
    segment32_3_eq primes32_4_eq

private def primes32_2 : List ℕ := segment32_2 ++ primes32_3

private theorem primes32_2_eq : primesIn 85481 87931 = primes32_2 := by
  unfold primes32_2
  exact primesIn_join_checked (a := 85481) (b := 85681) (c := 87931)
    (xs := segment32_2) (ys := primes32_3) (by decide) (by decide)
    segment32_2_eq primes32_3_eq

private def primes32_1 : List ℕ := segment32_1 ++ primes32_2

private theorem primes32_1_eq : primesIn 85281 87931 = primes32_1 := by
  unfold primes32_1
  exact primesIn_join_checked (a := 85281) (b := 85481) (c := 87931)
    (xs := segment32_1) (ys := primes32_2) (by decide) (by decide)
    segment32_1_eq primes32_2_eq

private def primes32_0 : List ℕ := segment32_0 ++ primes32_1

private theorem primes32_0_eq : primesIn 85081 87931 = primes32_0 := by
  unfold primes32_0
  exact primesIn_join_checked (a := 85081) (b := 85281) (c := 87931)
    (xs := segment32_0) (ys := primes32_1) (by decide) (by decide)
    segment32_0_eq primes32_1_eq

private def lengths32 : List ℕ := [6, 1, 1, 1, 1, 3, 6, 1, 3, 2, 3, 1, 1, 6, 1, 1, 4, 1, 2, 3, 3, 2, 3, 1, 3, 1, 1, 1, 1, 8, 1, 2, 2, 2, 4, 3, 3, 3, 4, 3, 6, 4, 1, 1, 4, 5, 2, 1, 4, 3, 3, 1, 3, 1, 2, 1, 2, 3, 2, 2, 1, 1, 6, 4, 3, 1, 1, 2, 3, 1, 1, 2, 2, 1, 2, 3, 3, 3, 2, 2, 3, 1, 1, 1, 2, 4, 3, 4, 6, 3, 7, 6, 2, 3, 1, 4, 1, 1, 4, 2]

theorem clusterBlock32 :
    VerifiedClusterBlock ⟨3000, 85081, some 85061⟩ ⟨3100, 87931, some 87917⟩ := by
  refine ⟨primes32_0, lengths32, primes32_0_eq, ?_, by decide +kernel⟩
  exact (encodedLengths_eq 3000 100 (by decide) (by decide +kernel)).trans (by decide +kernel)

private def segment33_0 : List ℕ := [87931, 87943, 87959, 87961, 87973, 87977, 87991, 88001, 88003, 88007, 88019, 88037, 88069, 88079, 88093, 88117, 88129]

private theorem segment33_0_eq : primesIn 87931 88131 = segment33_0 := by decide +kernel

private def segment33_1 : List ℕ := [88169, 88177, 88211, 88223, 88237, 88241, 88259, 88261, 88289, 88301, 88321, 88327]

private theorem segment33_1_eq : primesIn 88131 88331 = segment33_1 := by decide +kernel

private def segment33_2 : List ℕ := [88337, 88339, 88379, 88397, 88411, 88423, 88427, 88463, 88469, 88471, 88493, 88499, 88513, 88523]

private theorem segment33_2_eq : primesIn 88331 88531 = segment33_2 := by decide +kernel

private def segment33_3 : List ℕ := [88547, 88589, 88591, 88607, 88609, 88643, 88651, 88657, 88661, 88663, 88667, 88681, 88721, 88729]

private theorem segment33_3_eq : primesIn 88531 88731 = segment33_3 := by decide +kernel

private def segment33_4 : List ℕ := [88741, 88747, 88771, 88789, 88793, 88799, 88801, 88807, 88811, 88813, 88817, 88819, 88843, 88853, 88861, 88867, 88873, 88883, 88897, 88903, 88919]

private theorem segment33_4_eq : primesIn 88731 88931 = segment33_4 := by decide +kernel

private def segment33_5 : List ℕ := [88937, 88951, 88969, 88993, 88997, 89003, 89009, 89017, 89021, 89041, 89051, 89057, 89069, 89071, 89083, 89087, 89101, 89107, 89113, 89119, 89123]

private theorem segment33_5_eq : primesIn 88931 89131 = segment33_5 := by decide +kernel

private def segment33_6 : List ℕ := [89137, 89153, 89189, 89203, 89209, 89213, 89227, 89231, 89237, 89261, 89269, 89273, 89293, 89303, 89317, 89329]

private theorem segment33_6_eq : primesIn 89131 89331 = segment33_6 := by decide +kernel

private def segment33_7 : List ℕ := [89363, 89371, 89381, 89387, 89393, 89399, 89413, 89417, 89431, 89443, 89449, 89459, 89477, 89491, 89501, 89513, 89519, 89521, 89527]

private theorem segment33_7_eq : primesIn 89331 89531 = segment33_7 := by decide +kernel

private def segment33_8 : List ℕ := [89533, 89561, 89563, 89567, 89591, 89597, 89599, 89603, 89611, 89627, 89633, 89653, 89657, 89659, 89669, 89671, 89681, 89689]

private theorem segment33_8_eq : primesIn 89531 89731 = segment33_8 := by decide +kernel

private def segment33_9 : List ℕ := [89753, 89759, 89767, 89779, 89783, 89797, 89809, 89819, 89821, 89833, 89839, 89849, 89867, 89891, 89897, 89899, 89909, 89917, 89923]

private theorem segment33_9_eq : primesIn 89731 89931 = segment33_9 := by decide +kernel

private def segment33_10 : List ℕ := [89939, 89959, 89963, 89977, 89983, 89989, 90001, 90007, 90011, 90017, 90019, 90023, 90031, 90053, 90059, 90067, 90071, 90073, 90089, 90107, 90121, 90127]

private theorem segment33_10_eq : primesIn 89931 90131 = segment33_10 := by decide +kernel

private def segment33_11 : List ℕ := [90149, 90163, 90173, 90187, 90191, 90197, 90199, 90203, 90217, 90227, 90239, 90247, 90263, 90271, 90281, 90289, 90313]

private theorem segment33_11_eq : primesIn 90131 90331 = segment33_11 := by decide +kernel

private def segment33_12 : List ℕ := [90353, 90359, 90371, 90373, 90379, 90397, 90401, 90403, 90407, 90437, 90439, 90469, 90473, 90481, 90499, 90511, 90523, 90527, 90529]

private theorem segment33_12_eq : primesIn 90331 90531 = segment33_12 := by decide +kernel

private def segment33_13 : List ℕ := [90533, 90547, 90583, 90599, 90617, 90619]

private theorem segment33_13_eq : primesIn 90531 90631 = segment33_13 := by decide +kernel

private def primes33_13 : List ℕ := segment33_13

private theorem primes33_13_eq : primesIn 90531 90631 = primes33_13 :=
  segment33_13_eq

private def primes33_12 : List ℕ := segment33_12 ++ primes33_13

private theorem primes33_12_eq : primesIn 90331 90631 = primes33_12 := by
  unfold primes33_12
  exact primesIn_join_checked (a := 90331) (b := 90531) (c := 90631)
    (xs := segment33_12) (ys := primes33_13) (by decide) (by decide)
    segment33_12_eq primes33_13_eq

private def primes33_11 : List ℕ := segment33_11 ++ primes33_12

private theorem primes33_11_eq : primesIn 90131 90631 = primes33_11 := by
  unfold primes33_11
  exact primesIn_join_checked (a := 90131) (b := 90331) (c := 90631)
    (xs := segment33_11) (ys := primes33_12) (by decide) (by decide)
    segment33_11_eq primes33_12_eq

private def primes33_10 : List ℕ := segment33_10 ++ primes33_11

private theorem primes33_10_eq : primesIn 89931 90631 = primes33_10 := by
  unfold primes33_10
  exact primesIn_join_checked (a := 89931) (b := 90131) (c := 90631)
    (xs := segment33_10) (ys := primes33_11) (by decide) (by decide)
    segment33_10_eq primes33_11_eq

private def primes33_9 : List ℕ := segment33_9 ++ primes33_10

private theorem primes33_9_eq : primesIn 89731 90631 = primes33_9 := by
  unfold primes33_9
  exact primesIn_join_checked (a := 89731) (b := 89931) (c := 90631)
    (xs := segment33_9) (ys := primes33_10) (by decide) (by decide)
    segment33_9_eq primes33_10_eq

private def primes33_8 : List ℕ := segment33_8 ++ primes33_9

private theorem primes33_8_eq : primesIn 89531 90631 = primes33_8 := by
  unfold primes33_8
  exact primesIn_join_checked (a := 89531) (b := 89731) (c := 90631)
    (xs := segment33_8) (ys := primes33_9) (by decide) (by decide)
    segment33_8_eq primes33_9_eq

private def primes33_7 : List ℕ := segment33_7 ++ primes33_8

private theorem primes33_7_eq : primesIn 89331 90631 = primes33_7 := by
  unfold primes33_7
  exact primesIn_join_checked (a := 89331) (b := 89531) (c := 90631)
    (xs := segment33_7) (ys := primes33_8) (by decide) (by decide)
    segment33_7_eq primes33_8_eq

private def primes33_6 : List ℕ := segment33_6 ++ primes33_7

private theorem primes33_6_eq : primesIn 89131 90631 = primes33_6 := by
  unfold primes33_6
  exact primesIn_join_checked (a := 89131) (b := 89331) (c := 90631)
    (xs := segment33_6) (ys := primes33_7) (by decide) (by decide)
    segment33_6_eq primes33_7_eq

private def primes33_5 : List ℕ := segment33_5 ++ primes33_6

private theorem primes33_5_eq : primesIn 88931 90631 = primes33_5 := by
  unfold primes33_5
  exact primesIn_join_checked (a := 88931) (b := 89131) (c := 90631)
    (xs := segment33_5) (ys := primes33_6) (by decide) (by decide)
    segment33_5_eq primes33_6_eq

private def primes33_4 : List ℕ := segment33_4 ++ primes33_5

private theorem primes33_4_eq : primesIn 88731 90631 = primes33_4 := by
  unfold primes33_4
  exact primesIn_join_checked (a := 88731) (b := 88931) (c := 90631)
    (xs := segment33_4) (ys := primes33_5) (by decide) (by decide)
    segment33_4_eq primes33_5_eq

private def primes33_3 : List ℕ := segment33_3 ++ primes33_4

private theorem primes33_3_eq : primesIn 88531 90631 = primes33_3 := by
  unfold primes33_3
  exact primesIn_join_checked (a := 88531) (b := 88731) (c := 90631)
    (xs := segment33_3) (ys := primes33_4) (by decide) (by decide)
    segment33_3_eq primes33_4_eq

private def primes33_2 : List ℕ := segment33_2 ++ primes33_3

private theorem primes33_2_eq : primesIn 88331 90631 = primes33_2 := by
  unfold primes33_2
  exact primesIn_join_checked (a := 88331) (b := 88531) (c := 90631)
    (xs := segment33_2) (ys := primes33_3) (by decide) (by decide)
    segment33_2_eq primes33_3_eq

private def primes33_1 : List ℕ := segment33_1 ++ primes33_2

private theorem primes33_1_eq : primesIn 88131 90631 = primes33_1 := by
  unfold primes33_1
  exact primesIn_join_checked (a := 88131) (b := 88331) (c := 90631)
    (xs := segment33_1) (ys := primes33_2) (by decide) (by decide)
    segment33_1_eq primes33_2_eq

private def primes33_0 : List ℕ := segment33_0 ++ primes33_1

private theorem primes33_0_eq : primesIn 87931 90631 = primes33_0 := by
  unfold primes33_0
  exact primesIn_join_checked (a := 87931) (b := 88131) (c := 90631)
    (xs := segment33_0) (ys := primes33_1) (by decide) (by decide)
    segment33_0_eq primes33_1_eq

private def lengths33 : List ℕ := [1, 1, 2, 2, 4, 1, 1, 2, 1, 1, 1, 2, 1, 1, 2, 2, 1, 1, 4, 1, 1, 1, 2, 3, 2, 2, 1, 2, 2, 6, 1, 2, 2, 1, 9, 6, 2, 1, 1, 1, 1, 6, 3, 2, 2, 5, 1, 1, 1, 3, 3, 3, 2, 1, 1, 6, 2, 1, 3, 1, 2, 5, 3, 5, 2, 7, 3, 2, 1, 3, 3, 1, 6, 1, 2, 3, 7, 5, 1, 1, 2, 1, 2, 5, 2, 2, 4, 1, 2, 3, 4, 2, 3, 1, 1, 4, 1, 1, 1, 2]

theorem clusterBlock33 :
    VerifiedClusterBlock ⟨3100, 87931, some 87917⟩ ⟨3200, 90631, some 90619⟩ := by
  refine ⟨primes33_0, lengths33, primes33_0_eq, ?_, by decide +kernel⟩
  exact (encodedLengths_eq 3100 100 (by decide) (by decide +kernel)).trans (by decide +kernel)

private def segment34_0 : List ℕ := [90631, 90641, 90647, 90659, 90677, 90679, 90697, 90703, 90709, 90731, 90749, 90787, 90793, 90803, 90821, 90823]

private theorem segment34_0_eq : primesIn 90631 90831 = segment34_0 := by decide +kernel

private def segment34_1 : List ℕ := [90833, 90841, 90847, 90863, 90887, 90901, 90907, 90911, 90917, 90931, 90947, 90971, 90977, 90989, 90997, 91009, 91019]

private theorem segment34_1_eq : primesIn 90831 91031 = segment34_1 := by decide +kernel

private def segment34_2 : List ℕ := [91033, 91079, 91081, 91097, 91099, 91121, 91127, 91129, 91139, 91141, 91151, 91153, 91159, 91163, 91183, 91193, 91199, 91229]

private theorem segment34_2_eq : primesIn 91031 91231 = segment34_2 := by decide +kernel

private def segment34_3 : List ℕ := [91237, 91243, 91249, 91253, 91283, 91291, 91297, 91303, 91309, 91331, 91367, 91369, 91373, 91381, 91387, 91393, 91397, 91411, 91423]

private theorem segment34_3_eq : primesIn 91231 91431 = segment34_3 := by decide +kernel

private def segment34_4 : List ℕ := [91433, 91453, 91457, 91459, 91463, 91493, 91499, 91513, 91529, 91541, 91571, 91573, 91577, 91583, 91591, 91621]

private theorem segment34_4_eq : primesIn 91431 91631 = segment34_4 := by decide +kernel

private def segment34_5 : List ℕ := [91631, 91639, 91673, 91691, 91703, 91711, 91733, 91753, 91757, 91771, 91781, 91801, 91807, 91811, 91813, 91823]

private theorem segment34_5_eq : primesIn 91631 91831 = segment34_5 := by decide +kernel

private def segment34_6 : List ℕ := [91837, 91841, 91867, 91873, 91909, 91921, 91939, 91943, 91951, 91957, 91961, 91967, 91969, 91997, 92003, 92009]

private theorem segment34_6_eq : primesIn 91831 92031 = segment34_6 := by decide +kernel

private def segment34_7 : List ℕ := [92033, 92041, 92051, 92077, 92083, 92107, 92111, 92119, 92143, 92153, 92173, 92177, 92179, 92189, 92203, 92219, 92221, 92227]

private theorem segment34_7_eq : primesIn 92031 92231 = segment34_7 := by decide +kernel

private def segment34_8 : List ℕ := [92233, 92237, 92243, 92251, 92269, 92297, 92311, 92317, 92333, 92347, 92353, 92357, 92363, 92369, 92377, 92381, 92383, 92387, 92399, 92401, 92413, 92419]

private theorem segment34_8_eq : primesIn 92231 92431 = segment34_8 := by decide +kernel

private def segment34_9 : List ℕ := [92431, 92459, 92461, 92467, 92479, 92489, 92503, 92507, 92551, 92557, 92567, 92569, 92581, 92593, 92623, 92627]

private theorem segment34_9_eq : primesIn 92431 92631 = segment34_9 := by decide +kernel

private def segment34_10 : List ℕ := [92639, 92641, 92647, 92657, 92669, 92671, 92681, 92683, 92693, 92699, 92707, 92717, 92723, 92737, 92753, 92761, 92767, 92779, 92789, 92791, 92801, 92809, 92821]

private theorem segment34_10_eq : primesIn 92631 92831 = segment34_10 := by decide +kernel

private def segment34_11 : List ℕ := [92831, 92849, 92857, 92861, 92863, 92867, 92893, 92899, 92921, 92927, 92941, 92951, 92957, 92959, 92987, 92993, 93001]

private theorem segment34_11_eq : primesIn 92831 93031 = segment34_11 := by decide +kernel

private def segment34_12 : List ℕ := [93047, 93053, 93059, 93077, 93083, 93089, 93097, 93103, 93113, 93131, 93133, 93139, 93151, 93169, 93179, 93187, 93199, 93229]

private theorem segment34_12_eq : primesIn 93031 93231 = segment34_12 := by decide +kernel

private def segment34_13 : List ℕ := [93239, 93241, 93251, 93253, 93257, 93263, 93281, 93283, 93287, 93307, 93319, 93323, 93329, 93337, 93371, 93377, 93383, 93407, 93419, 93427]

private theorem segment34_13_eq : primesIn 93231 93431 = segment34_13 := by decide +kernel

private def segment34_14 : List ℕ := [93463, 93479, 93481, 93487, 93491, 93493, 93497, 93503, 93523, 93529, 93553, 93557, 93559, 93563, 93581, 93601, 93607, 93629]

private theorem segment34_14_eq : primesIn 93431 93631 = segment34_14 := by decide +kernel

private def segment34_15 : List ℕ := [93637]

private theorem segment34_15_eq : primesIn 93631 93683 = segment34_15 := by decide +kernel

private def primes34_15 : List ℕ := segment34_15

private theorem primes34_15_eq : primesIn 93631 93683 = primes34_15 :=
  segment34_15_eq

private def primes34_14 : List ℕ := segment34_14 ++ primes34_15

private theorem primes34_14_eq : primesIn 93431 93683 = primes34_14 := by
  unfold primes34_14
  exact primesIn_join_checked (a := 93431) (b := 93631) (c := 93683)
    (xs := segment34_14) (ys := primes34_15) (by decide) (by decide)
    segment34_14_eq primes34_15_eq

private def primes34_13 : List ℕ := segment34_13 ++ primes34_14

private theorem primes34_13_eq : primesIn 93231 93683 = primes34_13 := by
  unfold primes34_13
  exact primesIn_join_checked (a := 93231) (b := 93431) (c := 93683)
    (xs := segment34_13) (ys := primes34_14) (by decide) (by decide)
    segment34_13_eq primes34_14_eq

private def primes34_12 : List ℕ := segment34_12 ++ primes34_13

private theorem primes34_12_eq : primesIn 93031 93683 = primes34_12 := by
  unfold primes34_12
  exact primesIn_join_checked (a := 93031) (b := 93231) (c := 93683)
    (xs := segment34_12) (ys := primes34_13) (by decide) (by decide)
    segment34_12_eq primes34_13_eq

private def primes34_11 : List ℕ := segment34_11 ++ primes34_12

private theorem primes34_11_eq : primesIn 92831 93683 = primes34_11 := by
  unfold primes34_11
  exact primesIn_join_checked (a := 92831) (b := 93031) (c := 93683)
    (xs := segment34_11) (ys := primes34_12) (by decide) (by decide)
    segment34_11_eq primes34_12_eq

private def primes34_10 : List ℕ := segment34_10 ++ primes34_11

private theorem primes34_10_eq : primesIn 92631 93683 = primes34_10 := by
  unfold primes34_10
  exact primesIn_join_checked (a := 92631) (b := 92831) (c := 93683)
    (xs := segment34_10) (ys := primes34_11) (by decide) (by decide)
    segment34_10_eq primes34_11_eq

private def primes34_9 : List ℕ := segment34_9 ++ primes34_10

private theorem primes34_9_eq : primesIn 92431 93683 = primes34_9 := by
  unfold primes34_9
  exact primesIn_join_checked (a := 92431) (b := 92631) (c := 93683)
    (xs := segment34_9) (ys := primes34_10) (by decide) (by decide)
    segment34_9_eq primes34_10_eq

private def primes34_8 : List ℕ := segment34_8 ++ primes34_9

private theorem primes34_8_eq : primesIn 92231 93683 = primes34_8 := by
  unfold primes34_8
  exact primesIn_join_checked (a := 92231) (b := 92431) (c := 93683)
    (xs := segment34_8) (ys := primes34_9) (by decide) (by decide)
    segment34_8_eq primes34_9_eq

private def primes34_7 : List ℕ := segment34_7 ++ primes34_8

private theorem primes34_7_eq : primesIn 92031 93683 = primes34_7 := by
  unfold primes34_7
  exact primesIn_join_checked (a := 92031) (b := 92231) (c := 93683)
    (xs := segment34_7) (ys := primes34_8) (by decide) (by decide)
    segment34_7_eq primes34_8_eq

private def primes34_6 : List ℕ := segment34_6 ++ primes34_7

private theorem primes34_6_eq : primesIn 91831 93683 = primes34_6 := by
  unfold primes34_6
  exact primesIn_join_checked (a := 91831) (b := 92031) (c := 93683)
    (xs := segment34_6) (ys := primes34_7) (by decide) (by decide)
    segment34_6_eq primes34_7_eq

private def primes34_5 : List ℕ := segment34_5 ++ primes34_6

private theorem primes34_5_eq : primesIn 91631 93683 = primes34_5 := by
  unfold primes34_5
  exact primesIn_join_checked (a := 91631) (b := 91831) (c := 93683)
    (xs := segment34_5) (ys := primes34_6) (by decide) (by decide)
    segment34_5_eq primes34_6_eq

private def primes34_4 : List ℕ := segment34_4 ++ primes34_5

private theorem primes34_4_eq : primesIn 91431 93683 = primes34_4 := by
  unfold primes34_4
  exact primesIn_join_checked (a := 91431) (b := 91631) (c := 93683)
    (xs := segment34_4) (ys := primes34_5) (by decide) (by decide)
    segment34_4_eq primes34_5_eq

private def primes34_3 : List ℕ := segment34_3 ++ primes34_4

private theorem primes34_3_eq : primesIn 91231 93683 = primes34_3 := by
  unfold primes34_3
  exact primesIn_join_checked (a := 91231) (b := 91431) (c := 93683)
    (xs := segment34_3) (ys := primes34_4) (by decide) (by decide)
    segment34_3_eq primes34_4_eq

private def primes34_2 : List ℕ := segment34_2 ++ primes34_3

private theorem primes34_2_eq : primesIn 91031 93683 = primes34_2 := by
  unfold primes34_2
  exact primesIn_join_checked (a := 91031) (b := 91231) (c := 93683)
    (xs := segment34_2) (ys := primes34_3) (by decide) (by decide)
    segment34_2_eq primes34_3_eq

private def primes34_1 : List ℕ := segment34_1 ++ primes34_2

private theorem primes34_1_eq : primesIn 90831 93683 = primes34_1 := by
  unfold primes34_1
  exact primesIn_join_checked (a := 90831) (b := 91031) (c := 93683)
    (xs := segment34_1) (ys := primes34_2) (by decide) (by decide)
    segment34_1_eq primes34_2_eq

private def primes34_0 : List ℕ := segment34_0 ++ primes34_1

private theorem primes34_0_eq : primesIn 90631 93683 = primes34_0 := by
  unfold primes34_0
  exact primesIn_join_checked (a := 90631) (b := 90831) (c := 93683)
    (xs := segment34_0) (ys := primes34_1) (by decide) (by decide)
    segment34_0_eq primes34_1_eq

private def lengths34 : List ℕ := [3, 1, 2, 3, 1, 1, 3, 5, 1, 1, 4, 1, 1, 2, 2, 2, 1, 2, 2, 9, 3, 5, 5, 1, 7, 1, 2, 4, 2, 1, 1, 1, 5, 3, 1, 1, 2, 1, 2, 2, 5, 2, 2, 1, 1, 7, 3, 3, 2, 3, 2, 4, 1, 7, 1, 1, 2, 1, 9, 2, 2, 1, 3, 2, 2, 4, 1, 1, 2, 4, 9, 1, 3, 5, 2, 5, 2, 2, 4, 3, 3, 6, 3, 1, 3, 1, 7, 3, 1, 4, 3, 1, 2, 1, 7, 2, 4, 1, 2, 2]

theorem clusterBlock34 :
    VerifiedClusterBlock ⟨3200, 90631, some 90619⟩ ⟨3300, 93683, some 93637⟩ := by
  refine ⟨primes34_0, lengths34, primes34_0_eq, ?_, by decide +kernel⟩
  exact (encodedLengths_eq 3200 100 (by decide) (by decide +kernel)).trans (by decide +kernel)
