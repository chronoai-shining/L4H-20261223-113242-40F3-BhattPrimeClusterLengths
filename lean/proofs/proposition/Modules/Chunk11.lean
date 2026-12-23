import Blocks

private def segment55_0 : List ℕ := [148913, 148921, 148927, 148931, 148933, 148949, 148957, 148961, 148991, 148997, 149011, 149021, 149027, 149033, 149053, 149057, 149059, 149069, 149077, 149087, 149099, 149101, 149111]

private theorem segment55_0_eq : primesIn 148913 149113 = segment55_0 := by decide +kernel

private def segment55_1 : List ℕ := [149113, 149119, 149143, 149153, 149159, 149161, 149173, 149183, 149197, 149213, 149239, 149249, 149251, 149257, 149269, 149287, 149297, 149309]

private theorem segment55_1_eq : primesIn 149113 149313 = segment55_1 := by decide +kernel

private def segment55_2 : List ℕ := [149323, 149333, 149341, 149351, 149371, 149377, 149381, 149393, 149399, 149411, 149417, 149419, 149423, 149441, 149459, 149489, 149491, 149497, 149503]

private theorem segment55_2_eq : primesIn 149313 149513 = segment55_2 := by decide +kernel

private def segment55_3 : List ℕ := [149519, 149521, 149531, 149533, 149543, 149551, 149561, 149563, 149579, 149603, 149623, 149627, 149629, 149689, 149711]

private theorem segment55_3_eq : primesIn 149513 149713 = segment55_3 := by decide +kernel

private def segment55_4 : List ℕ := [149713, 149717, 149729, 149731, 149749, 149759, 149767, 149771, 149791, 149803, 149827, 149837, 149839, 149861, 149867, 149873, 149893, 149899, 149909, 149911]

private theorem segment55_4_eq : primesIn 149713 149913 = segment55_4 := by decide +kernel

private def segment55_5 : List ℕ := [149921, 149939, 149953, 149969, 149971, 149993, 150001, 150011, 150041, 150053, 150061, 150067, 150077, 150083, 150089, 150091, 150097, 150107]

private theorem segment55_5_eq : primesIn 149913 150113 = segment55_5 := by decide +kernel

private def segment55_6 : List ℕ := [150131, 150151, 150169, 150193, 150197, 150203, 150209, 150211, 150217, 150221, 150223, 150239, 150247, 150287, 150299, 150301]

private theorem segment55_6_eq : primesIn 150113 150313 = segment55_6 := by decide +kernel

private def segment55_7 : List ℕ := [150323, 150329, 150343, 150373, 150377, 150379, 150383, 150401, 150407, 150413, 150427, 150431, 150439, 150473, 150497, 150503]

private theorem segment55_7_eq : primesIn 150313 150513 = segment55_7 := by decide +kernel

private def segment55_8 : List ℕ := [150517, 150523, 150533, 150551, 150559, 150571, 150583, 150587, 150589, 150607, 150611, 150617, 150649, 150659, 150697, 150707]

private theorem segment55_8_eq : primesIn 150513 150713 = segment55_8 := by decide +kernel

private def segment55_9 : List ℕ := [150721, 150743, 150767, 150769, 150779, 150791, 150797, 150827, 150833, 150847, 150869, 150881, 150883, 150889, 150893, 150901, 150907]

private theorem segment55_9_eq : primesIn 150713 150913 = segment55_9 := by decide +kernel

private def segment55_10 : List ℕ := [150919, 150929, 150959, 150961, 150967, 150979, 150989, 150991, 151007, 151009, 151013, 151027, 151049, 151051, 151057, 151091]

private theorem segment55_10_eq : primesIn 150913 151113 = segment55_10 := by decide +kernel

private def segment55_11 : List ℕ := [151121, 151141, 151153, 151157, 151163, 151169, 151171, 151189, 151201, 151213, 151237, 151241, 151243, 151247, 151253, 151273, 151279, 151289, 151303]

private theorem segment55_11_eq : primesIn 151113 151313 = segment55_11 := by decide +kernel

private def segment55_12 : List ℕ := [151337, 151339, 151343, 151357, 151379, 151381, 151391, 151397, 151423, 151429, 151433, 151451, 151471, 151477, 151483, 151499, 151507]

private theorem segment55_12_eq : primesIn 151313 151513 = segment55_12 := by decide +kernel

private def segment55_13 : List ℕ := [151517, 151523, 151531, 151537, 151549, 151553, 151561, 151573, 151579, 151597, 151603, 151607, 151609, 151631, 151637, 151643, 151651, 151667, 151673, 151681, 151687, 151693, 151703]

private theorem segment55_13_eq : primesIn 151513 151713 = segment55_13 := by decide +kernel

private def segment55_14 : List ℕ := [151717, 151729, 151733, 151769, 151771]

private theorem segment55_14_eq : primesIn 151713 151783 = segment55_14 := by decide +kernel

private def primes55_14 : List ℕ := segment55_14

private theorem primes55_14_eq : primesIn 151713 151783 = primes55_14 :=
  segment55_14_eq

private def primes55_13 : List ℕ := segment55_13 ++ primes55_14

private theorem primes55_13_eq : primesIn 151513 151783 = primes55_13 := by
  unfold primes55_13
  exact primesIn_join_checked (a := 151513) (b := 151713) (c := 151783)
    (xs := segment55_13) (ys := primes55_14) (by decide) (by decide)
    segment55_13_eq primes55_14_eq

private def primes55_12 : List ℕ := segment55_12 ++ primes55_13

private theorem primes55_12_eq : primesIn 151313 151783 = primes55_12 := by
  unfold primes55_12
  exact primesIn_join_checked (a := 151313) (b := 151513) (c := 151783)
    (xs := segment55_12) (ys := primes55_13) (by decide) (by decide)
    segment55_12_eq primes55_13_eq

private def primes55_11 : List ℕ := segment55_11 ++ primes55_12

private theorem primes55_11_eq : primesIn 151113 151783 = primes55_11 := by
  unfold primes55_11
  exact primesIn_join_checked (a := 151113) (b := 151313) (c := 151783)
    (xs := segment55_11) (ys := primes55_12) (by decide) (by decide)
    segment55_11_eq primes55_12_eq

private def primes55_10 : List ℕ := segment55_10 ++ primes55_11

private theorem primes55_10_eq : primesIn 150913 151783 = primes55_10 := by
  unfold primes55_10
  exact primesIn_join_checked (a := 150913) (b := 151113) (c := 151783)
    (xs := segment55_10) (ys := primes55_11) (by decide) (by decide)
    segment55_10_eq primes55_11_eq

private def primes55_9 : List ℕ := segment55_9 ++ primes55_10

private theorem primes55_9_eq : primesIn 150713 151783 = primes55_9 := by
  unfold primes55_9
  exact primesIn_join_checked (a := 150713) (b := 150913) (c := 151783)
    (xs := segment55_9) (ys := primes55_10) (by decide) (by decide)
    segment55_9_eq primes55_10_eq

private def primes55_8 : List ℕ := segment55_8 ++ primes55_9

private theorem primes55_8_eq : primesIn 150513 151783 = primes55_8 := by
  unfold primes55_8
  exact primesIn_join_checked (a := 150513) (b := 150713) (c := 151783)
    (xs := segment55_8) (ys := primes55_9) (by decide) (by decide)
    segment55_8_eq primes55_9_eq

private def primes55_7 : List ℕ := segment55_7 ++ primes55_8

private theorem primes55_7_eq : primesIn 150313 151783 = primes55_7 := by
  unfold primes55_7
  exact primesIn_join_checked (a := 150313) (b := 150513) (c := 151783)
    (xs := segment55_7) (ys := primes55_8) (by decide) (by decide)
    segment55_7_eq primes55_8_eq

private def primes55_6 : List ℕ := segment55_6 ++ primes55_7

private theorem primes55_6_eq : primesIn 150113 151783 = primes55_6 := by
  unfold primes55_6
  exact primesIn_join_checked (a := 150113) (b := 150313) (c := 151783)
    (xs := segment55_6) (ys := primes55_7) (by decide) (by decide)
    segment55_6_eq primes55_7_eq

private def primes55_5 : List ℕ := segment55_5 ++ primes55_6

private theorem primes55_5_eq : primesIn 149913 151783 = primes55_5 := by
  unfold primes55_5
  exact primesIn_join_checked (a := 149913) (b := 150113) (c := 151783)
    (xs := segment55_5) (ys := primes55_6) (by decide) (by decide)
    segment55_5_eq primes55_6_eq

private def primes55_4 : List ℕ := segment55_4 ++ primes55_5

private theorem primes55_4_eq : primesIn 149713 151783 = primes55_4 := by
  unfold primes55_4
  exact primesIn_join_checked (a := 149713) (b := 149913) (c := 151783)
    (xs := segment55_4) (ys := primes55_5) (by decide) (by decide)
    segment55_4_eq primes55_5_eq

private def primes55_3 : List ℕ := segment55_3 ++ primes55_4

private theorem primes55_3_eq : primesIn 149513 151783 = primes55_3 := by
  unfold primes55_3
  exact primesIn_join_checked (a := 149513) (b := 149713) (c := 151783)
    (xs := segment55_3) (ys := primes55_4) (by decide) (by decide)
    segment55_3_eq primes55_4_eq

private def primes55_2 : List ℕ := segment55_2 ++ primes55_3

private theorem primes55_2_eq : primesIn 149313 151783 = primes55_2 := by
  unfold primes55_2
  exact primesIn_join_checked (a := 149313) (b := 149513) (c := 151783)
    (xs := segment55_2) (ys := primes55_3) (by decide) (by decide)
    segment55_2_eq primes55_3_eq

private def primes55_1 : List ℕ := segment55_1 ++ primes55_2

private theorem primes55_1_eq : primesIn 149113 151783 = primes55_1 := by
  unfold primes55_1
  exact primesIn_join_checked (a := 149113) (b := 149313) (c := 151783)
    (xs := segment55_1) (ys := primes55_2) (by decide) (by decide)
    segment55_1_eq primes55_2_eq

private def primes55_0 : List ℕ := segment55_0 ++ primes55_1

private theorem primes55_0_eq : primesIn 148913 151783 = primes55_0 := by
  unfold primes55_0
  exact primesIn_join_checked (a := 148913) (b := 149113) (c := 151783)
    (xs := segment55_0) (ys := primes55_1) (by decide) (by decide)
    segment55_0_eq primes55_1_eq

private def lengths55 : List ℕ := [5, 3, 2, 4, 6, 5, 4, 2, 1, 1, 4, 1, 2, 1, 4, 3, 2, 4, 1, 1, 4, 8, 1, 1, 3, 1, 3, 2, 4, 1, 1, 3, 3, 5, 1, 1, 2, 3, 1, 9, 1, 1, 1, 8, 2, 1, 2, 2, 1, 4, 3, 3, 1, 2, 3, 2, 1, 3, 3, 2, 2, 1, 1, 3, 2, 2, 1, 1, 6, 2, 3, 3, 3, 1, 3, 1, 1, 1, 5, 1, 1, 1, 5, 3, 1, 3, 1, 4, 3, 1, 3, 6, 3, 2, 4, 4, 6, 1, 2, 2]

theorem clusterBlock55 :
    VerifiedClusterBlock ⟨5300, 148913, some 148891⟩ ⟨5400, 151783, some 151771⟩ := by
  refine ⟨primes55_0, lengths55, primes55_0_eq, ?_, by decide +kernel⟩
  exact (encodedLengths_eq 5300 100 (by decide) (by decide +kernel)).trans (by decide +kernel)

private def segment56_0 : List ℕ := [151783, 151787, 151799, 151813, 151817, 151841, 151847, 151849, 151871, 151883, 151897, 151901, 151903, 151909, 151937, 151939, 151967, 151969]

private theorem segment56_0_eq : primesIn 151783 151983 = segment56_0 := by decide +kernel

private def segment56_1 : List ℕ := [152003, 152017, 152027, 152029, 152039, 152041, 152063, 152077, 152081, 152083, 152093, 152111, 152123, 152147]

private theorem segment56_1_eq : primesIn 151983 152183 = segment56_1 := by decide +kernel

private def segment56_2 : List ℕ := [152183, 152189, 152197, 152203, 152213, 152219, 152231, 152239, 152249, 152267, 152287, 152293, 152297, 152311, 152363, 152377, 152381]

private theorem segment56_2_eq : primesIn 152183 152383 = segment56_2 := by decide +kernel

private def segment56_3 : List ℕ := [152389, 152393, 152407, 152417, 152419, 152423, 152429, 152441, 152443, 152459, 152461, 152501, 152519, 152531, 152533, 152539, 152563, 152567]

private theorem segment56_3_eq : primesIn 152383 152583 = segment56_3 := by decide +kernel

private def segment56_4 : List ℕ := [152597, 152599, 152617, 152623, 152629, 152639, 152641, 152657, 152671, 152681, 152717, 152723, 152729, 152753, 152767, 152777]

private theorem segment56_4_eq : primesIn 152583 152783 = segment56_4 := by decide +kernel

private def segment56_5 : List ℕ := [152783, 152791, 152809, 152819, 152821, 152833, 152837, 152839, 152843, 152851, 152857, 152879, 152897, 152899, 152909, 152939, 152941, 152947, 152953, 152959, 152981]

private theorem segment56_5_eq : primesIn 152783 152983 = segment56_5 := by decide +kernel

private def segment56_6 : List ℕ := [152989, 152993, 153001, 153059, 153067, 153071, 153073, 153077, 153089, 153107, 153113, 153133, 153137, 153151]

private theorem segment56_6_eq : primesIn 152983 153183 = segment56_6 := by decide +kernel

private def segment56_7 : List ℕ := [153191, 153247, 153259, 153269, 153271, 153277, 153281, 153287, 153313, 153319, 153337, 153343, 153353, 153359, 153371, 153379]

private theorem segment56_7_eq : primesIn 153183 153383 = segment56_7 := by decide +kernel

private def segment56_8 : List ℕ := [153407, 153409, 153421, 153427, 153437, 153443, 153449, 153457, 153469, 153487, 153499, 153509, 153511, 153521, 153523, 153529, 153533, 153557, 153563]

private theorem segment56_8_eq : primesIn 153383 153583 = segment56_8 := by decide +kernel

private def segment56_9 : List ℕ := [153589, 153607, 153611, 153623, 153641, 153649, 153689, 153701, 153719, 153733, 153739, 153743, 153749, 153757, 153763]

private theorem segment56_9_eq : primesIn 153583 153783 = segment56_9 := by decide +kernel

private def segment56_10 : List ℕ := [153817, 153841, 153871, 153877, 153887, 153889, 153911, 153913, 153929, 153941, 153947, 153949, 153953]

private theorem segment56_10_eq : primesIn 153783 153983 = segment56_10 := by decide +kernel

private def segment56_11 : List ℕ := [153991, 153997, 154001, 154027, 154043, 154057, 154061, 154067, 154073, 154079, 154081, 154087, 154097, 154111, 154127, 154153, 154157, 154159, 154181]

private theorem segment56_11_eq : primesIn 153983 154183 = segment56_11 := by decide +kernel

private def segment56_12 : List ℕ := [154183, 154211, 154213, 154229, 154243, 154247, 154267, 154277, 154279, 154291, 154303, 154313, 154321, 154333, 154339, 154351, 154369, 154373]

private theorem segment56_12_eq : primesIn 154183 154383 = segment56_12 := by decide +kernel

private def segment56_13 : List ℕ := [154387, 154409, 154417, 154423, 154439, 154459, 154487, 154493, 154501, 154523, 154543, 154571, 154573, 154579]

private theorem segment56_13_eq : primesIn 154383 154583 = segment56_13 := by decide +kernel

private def segment56_14 : List ℕ := [154589, 154591, 154613, 154619, 154621]

private theorem segment56_14_eq : primesIn 154583 154643 = segment56_14 := by decide +kernel

private def primes56_14 : List ℕ := segment56_14

private theorem primes56_14_eq : primesIn 154583 154643 = primes56_14 :=
  segment56_14_eq

private def primes56_13 : List ℕ := segment56_13 ++ primes56_14

private theorem primes56_13_eq : primesIn 154383 154643 = primes56_13 := by
  unfold primes56_13
  exact primesIn_join_checked (a := 154383) (b := 154583) (c := 154643)
    (xs := segment56_13) (ys := primes56_14) (by decide) (by decide)
    segment56_13_eq primes56_14_eq

private def primes56_12 : List ℕ := segment56_12 ++ primes56_13

private theorem primes56_12_eq : primesIn 154183 154643 = primes56_12 := by
  unfold primes56_12
  exact primesIn_join_checked (a := 154183) (b := 154383) (c := 154643)
    (xs := segment56_12) (ys := primes56_13) (by decide) (by decide)
    segment56_12_eq primes56_13_eq

private def primes56_11 : List ℕ := segment56_11 ++ primes56_12

private theorem primes56_11_eq : primesIn 153983 154643 = primes56_11 := by
  unfold primes56_11
  exact primesIn_join_checked (a := 153983) (b := 154183) (c := 154643)
    (xs := segment56_11) (ys := primes56_12) (by decide) (by decide)
    segment56_11_eq primes56_12_eq

private def primes56_10 : List ℕ := segment56_10 ++ primes56_11

private theorem primes56_10_eq : primesIn 153783 154643 = primes56_10 := by
  unfold primes56_10
  exact primesIn_join_checked (a := 153783) (b := 153983) (c := 154643)
    (xs := segment56_10) (ys := primes56_11) (by decide) (by decide)
    segment56_10_eq primes56_11_eq

private def primes56_9 : List ℕ := segment56_9 ++ primes56_10

private theorem primes56_9_eq : primesIn 153583 154643 = primes56_9 := by
  unfold primes56_9
  exact primesIn_join_checked (a := 153583) (b := 153783) (c := 154643)
    (xs := segment56_9) (ys := primes56_10) (by decide) (by decide)
    segment56_9_eq primes56_10_eq

private def primes56_8 : List ℕ := segment56_8 ++ primes56_9

private theorem primes56_8_eq : primesIn 153383 154643 = primes56_8 := by
  unfold primes56_8
  exact primesIn_join_checked (a := 153383) (b := 153583) (c := 154643)
    (xs := segment56_8) (ys := primes56_9) (by decide) (by decide)
    segment56_8_eq primes56_9_eq

private def primes56_7 : List ℕ := segment56_7 ++ primes56_8

private theorem primes56_7_eq : primesIn 153183 154643 = primes56_7 := by
  unfold primes56_7
  exact primesIn_join_checked (a := 153183) (b := 153383) (c := 154643)
    (xs := segment56_7) (ys := primes56_8) (by decide) (by decide)
    segment56_7_eq primes56_8_eq

private def primes56_6 : List ℕ := segment56_6 ++ primes56_7

private theorem primes56_6_eq : primesIn 152983 154643 = primes56_6 := by
  unfold primes56_6
  exact primesIn_join_checked (a := 152983) (b := 153183) (c := 154643)
    (xs := segment56_6) (ys := primes56_7) (by decide) (by decide)
    segment56_6_eq primes56_7_eq

private def primes56_5 : List ℕ := segment56_5 ++ primes56_6

private theorem primes56_5_eq : primesIn 152783 154643 = primes56_5 := by
  unfold primes56_5
  exact primesIn_join_checked (a := 152783) (b := 152983) (c := 154643)
    (xs := segment56_5) (ys := primes56_6) (by decide) (by decide)
    segment56_5_eq primes56_6_eq

private def primes56_4 : List ℕ := segment56_4 ++ primes56_5

private theorem primes56_4_eq : primesIn 152583 154643 = primes56_4 := by
  unfold primes56_4
  exact primesIn_join_checked (a := 152583) (b := 152783) (c := 154643)
    (xs := segment56_4) (ys := primes56_5) (by decide) (by decide)
    segment56_4_eq primes56_5_eq

private def primes56_3 : List ℕ := segment56_3 ++ primes56_4

private theorem primes56_3_eq : primesIn 152383 154643 = primes56_3 := by
  unfold primes56_3
  exact primesIn_join_checked (a := 152383) (b := 152583) (c := 154643)
    (xs := segment56_3) (ys := primes56_4) (by decide) (by decide)
    segment56_3_eq primes56_4_eq

private def primes56_2 : List ℕ := segment56_2 ++ primes56_3

private theorem primes56_2_eq : primesIn 152183 154643 = primes56_2 := by
  unfold primes56_2
  exact primesIn_join_checked (a := 152183) (b := 152383) (c := 154643)
    (xs := segment56_2) (ys := primes56_3) (by decide) (by decide)
    segment56_2_eq primes56_3_eq

private def primes56_1 : List ℕ := segment56_1 ++ primes56_2

private theorem primes56_1_eq : primesIn 151983 154643 = primes56_1 := by
  unfold primes56_1
  exact primesIn_join_checked (a := 151983) (b := 152183) (c := 154643)
    (xs := segment56_1) (ys := primes56_2) (by decide) (by decide)
    segment56_1_eq primes56_2_eq

private def primes56_0 : List ℕ := segment56_0 ++ primes56_1

private theorem primes56_0_eq : primesIn 151783 154643 = primes56_0 := by
  unfold primes56_0
  exact primesIn_join_checked (a := 151783) (b := 151983) (c := 154643)
    (xs := segment56_0) (ys := primes56_1) (by decide) (by decide)
    segment56_0_eq primes56_1_eq

private def lengths56 : List ℕ := [2, 1, 2, 3, 1, 1, 4, 2, 2, 1, 5, 1, 4, 1, 1, 1, 6, 3, 1, 3, 1, 1, 4, 5, 2, 2, 1, 1, 3, 2, 2, 5, 1, 2, 3, 1, 4, 3, 6, 1, 3, 5, 4, 5, 1, 2, 2, 1, 1, 1, 6, 2, 4, 2, 2, 6, 1, 1, 7, 2, 1, 2, 1, 2, 1, 1, 1, 6, 1, 1, 4, 2, 1, 4, 3, 1, 1, 8, 1, 1, 3, 2, 2, 1, 2, 3, 1, 3, 2, 1, 2, 1, 3, 1, 1, 3, 1, 1, 5, 3]

theorem clusterBlock56 :
    VerifiedClusterBlock ⟨5400, 151783, some 151771⟩ ⟨5500, 154643, some 154621⟩ := by
  refine ⟨primes56_0, lengths56, primes56_0_eq, ?_, by decide +kernel⟩
  exact (encodedLengths_eq 5400 100 (by decide) (by decide +kernel)).trans (by decide +kernel)

private def segment57_0 : List ℕ := [154643, 154667, 154669, 154681, 154691, 154699, 154723, 154727, 154733, 154747, 154753, 154769, 154787, 154789, 154799, 154807, 154823, 154841]

private theorem segment57_0_eq : primesIn 154643 154843 = segment57_0 := by decide +kernel

private def segment57_1 : List ℕ := [154849, 154871, 154873, 154877, 154883, 154897, 154927, 154933, 154937, 154943, 154981, 154991, 155003, 155009, 155017, 155027]

private theorem segment57_1_eq : primesIn 154843 155043 = segment57_1 := by decide +kernel

private def segment57_2 : List ℕ := [155047, 155069, 155081, 155083, 155087, 155119, 155137, 155153, 155161, 155167, 155171, 155191, 155201, 155203, 155209, 155219, 155231]

private theorem segment57_2_eq : primesIn 155043 155243 = segment57_2 := by decide +kernel

private def segment57_3 : List ℕ := [155251, 155269, 155291, 155299, 155303, 155317, 155327, 155333, 155371, 155377, 155381, 155383, 155387, 155399, 155413, 155423]

private theorem segment57_3_eq : primesIn 155243 155443 = segment57_3 := by decide +kernel

private def segment57_4 : List ℕ := [155443, 155453, 155461, 155473, 155501, 155509, 155521, 155537, 155539, 155557, 155569, 155579, 155581, 155593, 155599, 155609, 155621, 155627]

private theorem segment57_4_eq : primesIn 155443 155643 = segment57_4 := by decide +kernel

private def segment57_5 : List ℕ := [155653, 155657, 155663, 155671, 155689, 155693, 155699, 155707, 155717, 155719, 155723, 155731, 155741, 155747, 155773, 155777, 155783, 155797, 155801, 155809, 155821, 155833]

private theorem segment57_5_eq : primesIn 155643 155843 = segment57_5 := by decide +kernel

private def segment57_6 : List ℕ := [155849, 155851, 155861, 155863, 155887, 155891, 155893, 155921, 156007, 156011, 156019, 156041]

private theorem segment57_6_eq : primesIn 155843 156043 = segment57_6 := by decide +kernel

private def segment57_7 : List ℕ := [156059, 156061, 156071, 156089, 156109, 156119, 156127, 156131, 156139, 156151, 156157, 156217, 156227, 156229, 156241]

private theorem segment57_7_eq : primesIn 156043 156243 = segment57_7 := by decide +kernel

private def segment57_8 : List ℕ := [156253, 156257, 156259, 156269, 156307, 156319, 156329, 156347, 156353, 156361, 156371, 156419, 156421, 156437]

private theorem segment57_8_eq : primesIn 156243 156443 = segment57_8 := by decide +kernel

private def segment57_9 : List ℕ := [156467, 156487, 156491, 156493, 156511, 156521, 156539, 156577, 156589, 156593, 156601, 156619, 156623, 156631, 156641]

private theorem segment57_9_eq : primesIn 156443 156643 = segment57_9 := by decide +kernel

private def segment57_10 : List ℕ := [156659, 156671, 156677, 156679, 156683, 156691, 156703, 156707, 156719, 156727, 156733, 156749, 156781, 156797, 156799, 156817, 156823, 156833, 156841]

private theorem segment57_10_eq : primesIn 156643 156843 = segment57_10 := by decide +kernel

private def segment57_11 : List ℕ := [156887, 156899, 156901, 156913, 156941, 156943, 156967, 156971, 156979, 157007, 157013, 157019, 157037]

private theorem segment57_11_eq : primesIn 156843 157043 = segment57_11 := by decide +kernel

private def segment57_12 : List ℕ := [157049, 157051, 157057, 157061, 157081, 157103, 157109, 157127, 157133, 157141, 157163, 157177, 157181, 157189, 157207, 157211, 157217, 157219, 157229, 157231]

private theorem segment57_12_eq : primesIn 157043 157243 = segment57_12 := by decide +kernel

private def segment57_13 : List ℕ := [157243, 157247, 157253, 157259, 157271, 157273, 157277, 157279, 157291, 157303, 157307, 157321, 157327, 157349, 157351, 157363, 157393, 157411, 157427, 157429, 157433]

private theorem segment57_13_eq : primesIn 157243 157443 = segment57_13 := by decide +kernel

private def segment57_14 : List ℕ := []

private theorem segment57_14_eq : primesIn 157443 157457 = segment57_14 := by decide +kernel

private def primes57_14 : List ℕ := segment57_14

private theorem primes57_14_eq : primesIn 157443 157457 = primes57_14 :=
  segment57_14_eq

private def primes57_13 : List ℕ := segment57_13 ++ primes57_14

private theorem primes57_13_eq : primesIn 157243 157457 = primes57_13 := by
  unfold primes57_13
  exact primesIn_join_checked (a := 157243) (b := 157443) (c := 157457)
    (xs := segment57_13) (ys := primes57_14) (by decide) (by decide)
    segment57_13_eq primes57_14_eq

private def primes57_12 : List ℕ := segment57_12 ++ primes57_13

private theorem primes57_12_eq : primesIn 157043 157457 = primes57_12 := by
  unfold primes57_12
  exact primesIn_join_checked (a := 157043) (b := 157243) (c := 157457)
    (xs := segment57_12) (ys := primes57_13) (by decide) (by decide)
    segment57_12_eq primes57_13_eq

private def primes57_11 : List ℕ := segment57_11 ++ primes57_12

private theorem primes57_11_eq : primesIn 156843 157457 = primes57_11 := by
  unfold primes57_11
  exact primesIn_join_checked (a := 156843) (b := 157043) (c := 157457)
    (xs := segment57_11) (ys := primes57_12) (by decide) (by decide)
    segment57_11_eq primes57_12_eq

private def primes57_10 : List ℕ := segment57_10 ++ primes57_11

private theorem primes57_10_eq : primesIn 156643 157457 = primes57_10 := by
  unfold primes57_10
  exact primesIn_join_checked (a := 156643) (b := 156843) (c := 157457)
    (xs := segment57_10) (ys := primes57_11) (by decide) (by decide)
    segment57_10_eq primes57_11_eq

private def primes57_9 : List ℕ := segment57_9 ++ primes57_10

private theorem primes57_9_eq : primesIn 156443 157457 = primes57_9 := by
  unfold primes57_9
  exact primesIn_join_checked (a := 156443) (b := 156643) (c := 157457)
    (xs := segment57_9) (ys := primes57_10) (by decide) (by decide)
    segment57_9_eq primes57_10_eq

private def primes57_8 : List ℕ := segment57_8 ++ primes57_9

private theorem primes57_8_eq : primesIn 156243 157457 = primes57_8 := by
  unfold primes57_8
  exact primesIn_join_checked (a := 156243) (b := 156443) (c := 157457)
    (xs := segment57_8) (ys := primes57_9) (by decide) (by decide)
    segment57_8_eq primes57_9_eq

private def primes57_7 : List ℕ := segment57_7 ++ primes57_8

private theorem primes57_7_eq : primesIn 156043 157457 = primes57_7 := by
  unfold primes57_7
  exact primesIn_join_checked (a := 156043) (b := 156243) (c := 157457)
    (xs := segment57_7) (ys := primes57_8) (by decide) (by decide)
    segment57_7_eq primes57_8_eq

private def primes57_6 : List ℕ := segment57_6 ++ primes57_7

private theorem primes57_6_eq : primesIn 155843 157457 = primes57_6 := by
  unfold primes57_6
  exact primesIn_join_checked (a := 155843) (b := 156043) (c := 157457)
    (xs := segment57_6) (ys := primes57_7) (by decide) (by decide)
    segment57_6_eq primes57_7_eq

private def primes57_5 : List ℕ := segment57_5 ++ primes57_6

private theorem primes57_5_eq : primesIn 155643 157457 = primes57_5 := by
  unfold primes57_5
  exact primesIn_join_checked (a := 155643) (b := 155843) (c := 157457)
    (xs := segment57_5) (ys := primes57_6) (by decide) (by decide)
    segment57_5_eq primes57_6_eq

private def primes57_4 : List ℕ := segment57_4 ++ primes57_5

private theorem primes57_4_eq : primesIn 155443 157457 = primes57_4 := by
  unfold primes57_4
  exact primesIn_join_checked (a := 155443) (b := 155643) (c := 157457)
    (xs := segment57_4) (ys := primes57_5) (by decide) (by decide)
    segment57_4_eq primes57_5_eq

private def primes57_3 : List ℕ := segment57_3 ++ primes57_4

private theorem primes57_3_eq : primesIn 155243 157457 = primes57_3 := by
  unfold primes57_3
  exact primesIn_join_checked (a := 155243) (b := 155443) (c := 157457)
    (xs := segment57_3) (ys := primes57_4) (by decide) (by decide)
    segment57_3_eq primes57_4_eq

private def primes57_2 : List ℕ := segment57_2 ++ primes57_3

private theorem primes57_2_eq : primesIn 155043 157457 = primes57_2 := by
  unfold primes57_2
  exact primesIn_join_checked (a := 155043) (b := 155243) (c := 157457)
    (xs := segment57_2) (ys := primes57_3) (by decide) (by decide)
    segment57_2_eq primes57_3_eq

private def primes57_1 : List ℕ := segment57_1 ++ primes57_2

private theorem primes57_1_eq : primesIn 154843 157457 = primes57_1 := by
  unfold primes57_1
  exact primesIn_join_checked (a := 154843) (b := 155043) (c := 157457)
    (xs := segment57_1) (ys := primes57_2) (by decide) (by decide)
    segment57_1_eq primes57_2_eq

private def primes57_0 : List ℕ := segment57_0 ++ primes57_1

private theorem primes57_0_eq : primesIn 154643 157457 = primes57_0 := by
  unfold primes57_0
  exact primesIn_join_checked (a := 154643) (b := 154843) (c := 157457)
    (xs := segment57_0) (ys := primes57_1) (by decide) (by decide)
    segment57_0_eq primes57_1_eq

private def lengths57 : List ℕ := [1, 2, 3, 3, 2, 1, 4, 1, 2, 4, 1, 4, 2, 4, 1, 1, 3, 1, 1, 4, 5, 1, 1, 1, 3, 3, 5, 1, 2, 3, 1, 2, 1, 2, 1, 3, 3, 2, 4, 10, 3, 3, 1, 1, 4, 3, 1, 3, 1, 3, 1, 5, 2, 3, 1, 4, 1, 2, 4, 2, 1, 1, 3, 2, 1, 1, 3, 4, 1, 5, 2, 3, 1, 1, 2, 4, 1, 2, 1, 2, 3, 3, 1, 4, 1, 2, 3, 1, 3, 6, 4, 4, 1, 2, 2, 2, 1, 1, 1, 3]

theorem clusterBlock57 :
    VerifiedClusterBlock ⟨5500, 154643, some 154621⟩ ⟨5600, 157457, some 157433⟩ := by
  refine ⟨primes57_0, lengths57, primes57_0_eq, ?_, by decide +kernel⟩
  exact (encodedLengths_eq 5500 100 (by decide) (by decide +kernel)).trans (by decide +kernel)

private def segment58_0 : List ℕ := [157457, 157477, 157483, 157489, 157513, 157519, 157523, 157543, 157559, 157561, 157571, 157579, 157627, 157637, 157639, 157649]

private theorem segment58_0_eq : primesIn 157457 157657 = segment58_0 := by decide +kernel

private def segment58_1 : List ℕ := [157667, 157669, 157679, 157721, 157733, 157739, 157747, 157769, 157771, 157793, 157799, 157813, 157823, 157831, 157837, 157841]

private theorem segment58_1_eq : primesIn 157657 157857 = segment58_1 := by decide +kernel

private def segment58_2 : List ℕ := [157867, 157877, 157889, 157897, 157901, 157907, 157931, 157933, 157951, 157991, 157999, 158003, 158009, 158017, 158029, 158047]

private theorem segment58_2_eq : primesIn 157857 158057 = segment58_2 := by decide +kernel

private def segment58_3 : List ℕ := [158071, 158077, 158113, 158129, 158141, 158143, 158161, 158189, 158201, 158209, 158227, 158231, 158233, 158243]

private theorem segment58_3_eq : primesIn 158057 158257 = segment58_3 := by decide +kernel

private def segment58_4 : List ℕ := [158261, 158269, 158293, 158303, 158329, 158341, 158351, 158357, 158359, 158363, 158371, 158393, 158407, 158419, 158429, 158443, 158449]

private theorem segment58_4_eq : primesIn 158257 158457 = segment58_4 := by decide +kernel

private def segment58_5 : List ℕ := [158489, 158507, 158519, 158527, 158537, 158551, 158563, 158567, 158573, 158581, 158591, 158597, 158611, 158617, 158621, 158633, 158647]

private theorem segment58_5_eq : primesIn 158457 158657 = segment58_5 := by decide +kernel

private def segment58_6 : List ℕ := [158657, 158663, 158699, 158731, 158747, 158749, 158759, 158761, 158771, 158777, 158791, 158803, 158843, 158849]

private theorem segment58_6_eq : primesIn 158657 158857 = segment58_6 := by decide +kernel

private def segment58_7 : List ℕ := [158863, 158867, 158881, 158909, 158923, 158927, 158941, 158959, 158981, 158993, 159013, 159017, 159023]

private theorem segment58_7_eq : primesIn 158857 159057 = segment58_7 := by decide +kernel

private def segment58_8 : List ℕ := [159059, 159073, 159079, 159097, 159113, 159119, 159157, 159161, 159167, 159169, 159179, 159191, 159193, 159199, 159209, 159223, 159227, 159233]

private theorem segment58_8_eq : primesIn 159057 159257 = segment58_8 := by decide +kernel

private def segment58_9 : List ℕ := [159287, 159293, 159311, 159319, 159337, 159347, 159349, 159361, 159389, 159403, 159407, 159421, 159431, 159437]

private theorem segment58_9_eq : primesIn 159257 159457 = segment58_9 := by decide +kernel

private def segment58_10 : List ℕ := [159457, 159463, 159469, 159473, 159491, 159499, 159503, 159521, 159539, 159541, 159553, 159563, 159569, 159571, 159589, 159617, 159623, 159629, 159631]

private theorem segment58_10_eq : primesIn 159457 159657 = segment58_10 := by decide +kernel

private def segment58_11 : List ℕ := [159667, 159671, 159673, 159683, 159697, 159701, 159707, 159721, 159737, 159739, 159763, 159769, 159773, 159779, 159787, 159791, 159793, 159799, 159811, 159833, 159839, 159853]

private theorem segment58_11_eq : primesIn 159657 159857 = segment58_11 := by decide +kernel

private def segment58_12 : List ℕ := [159857, 159869, 159871, 159899, 159911, 159931, 159937, 159977, 159979, 160001, 160009, 160019, 160031, 160033, 160049]

private theorem segment58_12_eq : primesIn 159857 160057 = segment58_12 := by decide +kernel

private def segment58_13 : List ℕ := [160073, 160079, 160081, 160087, 160091, 160093, 160117, 160141, 160159, 160163, 160169, 160183]

private theorem segment58_13_eq : primesIn 160057 160201 = segment58_13 := by decide +kernel

private def primes58_13 : List ℕ := segment58_13

private theorem primes58_13_eq : primesIn 160057 160201 = primes58_13 :=
  segment58_13_eq

private def primes58_12 : List ℕ := segment58_12 ++ primes58_13

private theorem primes58_12_eq : primesIn 159857 160201 = primes58_12 := by
  unfold primes58_12
  exact primesIn_join_checked (a := 159857) (b := 160057) (c := 160201)
    (xs := segment58_12) (ys := primes58_13) (by decide) (by decide)
    segment58_12_eq primes58_13_eq

private def primes58_11 : List ℕ := segment58_11 ++ primes58_12

private theorem primes58_11_eq : primesIn 159657 160201 = primes58_11 := by
  unfold primes58_11
  exact primesIn_join_checked (a := 159657) (b := 159857) (c := 160201)
    (xs := segment58_11) (ys := primes58_12) (by decide) (by decide)
    segment58_11_eq primes58_12_eq

private def primes58_10 : List ℕ := segment58_10 ++ primes58_11

private theorem primes58_10_eq : primesIn 159457 160201 = primes58_10 := by
  unfold primes58_10
  exact primesIn_join_checked (a := 159457) (b := 159657) (c := 160201)
    (xs := segment58_10) (ys := primes58_11) (by decide) (by decide)
    segment58_10_eq primes58_11_eq

private def primes58_9 : List ℕ := segment58_9 ++ primes58_10

private theorem primes58_9_eq : primesIn 159257 160201 = primes58_9 := by
  unfold primes58_9
  exact primesIn_join_checked (a := 159257) (b := 159457) (c := 160201)
    (xs := segment58_9) (ys := primes58_10) (by decide) (by decide)
    segment58_9_eq primes58_10_eq

private def primes58_8 : List ℕ := segment58_8 ++ primes58_9

private theorem primes58_8_eq : primesIn 159057 160201 = primes58_8 := by
  unfold primes58_8
  exact primesIn_join_checked (a := 159057) (b := 159257) (c := 160201)
    (xs := segment58_8) (ys := primes58_9) (by decide) (by decide)
    segment58_8_eq primes58_9_eq

private def primes58_7 : List ℕ := segment58_7 ++ primes58_8

private theorem primes58_7_eq : primesIn 158857 160201 = primes58_7 := by
  unfold primes58_7
  exact primesIn_join_checked (a := 158857) (b := 159057) (c := 160201)
    (xs := segment58_7) (ys := primes58_8) (by decide) (by decide)
    segment58_7_eq primes58_8_eq

private def primes58_6 : List ℕ := segment58_6 ++ primes58_7

private theorem primes58_6_eq : primesIn 158657 160201 = primes58_6 := by
  unfold primes58_6
  exact primesIn_join_checked (a := 158657) (b := 158857) (c := 160201)
    (xs := segment58_6) (ys := primes58_7) (by decide) (by decide)
    segment58_6_eq primes58_7_eq

private def primes58_5 : List ℕ := segment58_5 ++ primes58_6

private theorem primes58_5_eq : primesIn 158457 160201 = primes58_5 := by
  unfold primes58_5
  exact primesIn_join_checked (a := 158457) (b := 158657) (c := 160201)
    (xs := segment58_5) (ys := primes58_6) (by decide) (by decide)
    segment58_5_eq primes58_6_eq

private def primes58_4 : List ℕ := segment58_4 ++ primes58_5

private theorem primes58_4_eq : primesIn 158257 160201 = primes58_4 := by
  unfold primes58_4
  exact primesIn_join_checked (a := 158257) (b := 158457) (c := 160201)
    (xs := segment58_4) (ys := primes58_5) (by decide) (by decide)
    segment58_4_eq primes58_5_eq

private def primes58_3 : List ℕ := segment58_3 ++ primes58_4

private theorem primes58_3_eq : primesIn 158057 160201 = primes58_3 := by
  unfold primes58_3
  exact primesIn_join_checked (a := 158057) (b := 158257) (c := 160201)
    (xs := segment58_3) (ys := primes58_4) (by decide) (by decide)
    segment58_3_eq primes58_4_eq

private def primes58_2 : List ℕ := segment58_2 ++ primes58_3

private theorem primes58_2_eq : primesIn 157857 160201 = primes58_2 := by
  unfold primes58_2
  exact primesIn_join_checked (a := 157857) (b := 158057) (c := 160201)
    (xs := segment58_2) (ys := primes58_3) (by decide) (by decide)
    segment58_2_eq primes58_3_eq

private def primes58_1 : List ℕ := segment58_1 ++ primes58_2

private theorem primes58_1_eq : primesIn 157657 160201 = primes58_1 := by
  unfold primes58_1
  exact primesIn_join_checked (a := 157657) (b := 157857) (c := 160201)
    (xs := segment58_1) (ys := primes58_2) (by decide) (by decide)
    segment58_1_eq primes58_2_eq

private def primes58_0 : List ℕ := segment58_0 ++ primes58_1

private theorem primes58_0_eq : primesIn 157457 160201 = primes58_0 := by
  unfold primes58_0
  exact primesIn_join_checked (a := 157457) (b := 157657) (c := 160201)
    (xs := segment58_0) (ys := primes58_1) (by decide) (by decide)
    segment58_0_eq primes58_1_eq

private def lengths58 : List ℕ := [1, 3, 3, 1, 4, 4, 3, 1, 3, 2, 2, 5, 2, 4, 2, 1, 5, 1, 1, 2, 1, 1, 2, 1, 1, 2, 4, 2, 2, 1, 6, 1, 1, 2, 2, 1, 1, 3, 1, 6, 3, 1, 3, 1, 1, 6, 1, 1, 2, 2, 1, 1, 2, 1, 1, 1, 1, 3, 1, 2, 1, 2, 5, 4, 3, 2, 2, 3, 1, 1, 2, 3, 4, 3, 1, 2, 4, 1, 4, 4, 3, 1, 2, 8, 1, 2, 2, 2, 1, 1, 2, 2, 3, 2, 1, 6, 1, 1, 3, 1]

theorem clusterBlock58 :
    VerifiedClusterBlock ⟨5600, 157457, some 157433⟩ ⟨5700, 160201, some 160183⟩ := by
  refine ⟨primes58_0, lengths58, primes58_0_eq, ?_, by decide +kernel⟩
  exact (encodedLengths_eq 5600 100 (by decide) (by decide +kernel)).trans (by decide +kernel)

private def segment59_0 : List ℕ := [160201, 160207, 160217, 160231, 160243, 160253, 160309, 160313, 160319, 160343, 160357, 160367, 160373, 160387, 160397]

private theorem segment59_0_eq : primesIn 160201 160401 = segment59_0 := by decide +kernel

private def segment59_1 : List ℕ := [160403, 160409, 160423, 160441, 160453, 160481, 160483, 160499, 160507, 160541, 160553, 160579, 160583, 160591]

private theorem segment59_1_eq : primesIn 160401 160601 = segment59_1 := by decide +kernel

private def segment59_2 : List ℕ := [160603, 160619, 160621, 160627, 160637, 160639, 160649, 160651, 160663, 160669, 160681, 160687, 160697, 160709, 160711, 160723, 160739, 160751, 160753, 160757, 160781, 160789]

private theorem segment59_2_eq : primesIn 160601 160801 = segment59_2 := by decide +kernel

private def segment59_3 : List ℕ := [160807, 160813, 160817, 160829, 160841, 160861, 160877, 160879, 160883, 160903, 160907, 160933, 160967, 160969, 160981, 160997]

private theorem segment59_3_eq : primesIn 160801 161001 = segment59_3 := by decide +kernel

private def segment59_4 : List ℕ := [161009, 161017, 161033, 161039, 161047, 161053, 161059, 161071, 161087, 161093, 161123, 161137, 161141, 161149, 161159, 161167]

private theorem segment59_4_eq : primesIn 161001 161201 = segment59_4 := by decide +kernel

private def segment59_5 : List ℕ := [161201, 161221, 161233, 161237, 161263, 161267, 161281, 161303, 161309, 161323, 161333, 161339, 161341, 161363, 161377, 161387]

private theorem segment59_5_eq : primesIn 161201 161401 = segment59_5 := by decide +kernel

private def segment59_6 : List ℕ := [161407, 161411, 161453, 161459, 161461, 161471, 161503, 161507, 161521, 161527, 161531, 161543, 161561, 161563, 161569, 161573, 161591, 161599]

private theorem segment59_6_eq : primesIn 161401 161601 = segment59_6 := by decide +kernel

private def segment59_7 : List ℕ := [161611, 161627, 161639, 161641, 161659, 161683, 161717, 161729, 161731, 161741, 161743, 161753, 161761, 161771, 161773, 161779, 161783]

private theorem segment59_7_eq : primesIn 161601 161801 = segment59_7 := by decide +kernel

private def segment59_8 : List ℕ := [161807, 161831, 161839, 161869, 161873, 161879, 161881, 161911, 161921, 161923, 161947, 161957, 161969, 161971, 161977, 161983, 161999]

private theorem segment59_8_eq : primesIn 161801 162001 = segment59_8 := by decide +kernel

private def segment59_9 : List ℕ := [162007, 162011, 162017, 162053, 162059, 162079, 162091, 162109, 162119, 162143]

private theorem segment59_9_eq : primesIn 162001 162201 = segment59_9 := by decide +kernel

private def segment59_10 : List ℕ := [162209, 162221, 162229, 162251, 162257, 162263, 162269, 162277, 162287, 162289, 162293, 162343, 162359, 162389, 162391]

private theorem segment59_10_eq : primesIn 162201 162401 = segment59_10 := by decide +kernel

private def segment59_11 : List ℕ := [162413, 162419, 162439, 162451, 162457, 162473, 162493, 162499, 162517, 162523, 162527, 162529, 162553, 162557, 162563, 162577, 162593]

private theorem segment59_11_eq : primesIn 162401 162601 = segment59_11 := by decide +kernel

private def segment59_12 : List ℕ := [162601, 162611, 162623, 162629, 162641, 162649, 162671, 162677, 162683, 162691, 162703, 162709, 162713, 162727, 162731, 162739, 162749, 162751, 162779, 162787, 162791]

private theorem segment59_12_eq : primesIn 162601 162801 = segment59_12 := by decide +kernel

private def segment59_13 : List ℕ := [162821, 162823, 162829, 162839, 162847, 162853, 162859, 162881, 162889, 162901, 162907, 162917, 162937, 162947]

private theorem segment59_13_eq : primesIn 162801 162971 = segment59_13 := by decide +kernel

private def primes59_13 : List ℕ := segment59_13

private theorem primes59_13_eq : primesIn 162801 162971 = primes59_13 :=
  segment59_13_eq

private def primes59_12 : List ℕ := segment59_12 ++ primes59_13

private theorem primes59_12_eq : primesIn 162601 162971 = primes59_12 := by
  unfold primes59_12
  exact primesIn_join_checked (a := 162601) (b := 162801) (c := 162971)
    (xs := segment59_12) (ys := primes59_13) (by decide) (by decide)
    segment59_12_eq primes59_13_eq

private def primes59_11 : List ℕ := segment59_11 ++ primes59_12

private theorem primes59_11_eq : primesIn 162401 162971 = primes59_11 := by
  unfold primes59_11
  exact primesIn_join_checked (a := 162401) (b := 162601) (c := 162971)
    (xs := segment59_11) (ys := primes59_12) (by decide) (by decide)
    segment59_11_eq primes59_12_eq

private def primes59_10 : List ℕ := segment59_10 ++ primes59_11

private theorem primes59_10_eq : primesIn 162201 162971 = primes59_10 := by
  unfold primes59_10
  exact primesIn_join_checked (a := 162201) (b := 162401) (c := 162971)
    (xs := segment59_10) (ys := primes59_11) (by decide) (by decide)
    segment59_10_eq primes59_11_eq

private def primes59_9 : List ℕ := segment59_9 ++ primes59_10

private theorem primes59_9_eq : primesIn 162001 162971 = primes59_9 := by
  unfold primes59_9
  exact primesIn_join_checked (a := 162001) (b := 162201) (c := 162971)
    (xs := segment59_9) (ys := primes59_10) (by decide) (by decide)
    segment59_9_eq primes59_10_eq

private def primes59_8 : List ℕ := segment59_8 ++ primes59_9

private theorem primes59_8_eq : primesIn 161801 162971 = primes59_8 := by
  unfold primes59_8
  exact primesIn_join_checked (a := 161801) (b := 162001) (c := 162971)
    (xs := segment59_8) (ys := primes59_9) (by decide) (by decide)
    segment59_8_eq primes59_9_eq

private def primes59_7 : List ℕ := segment59_7 ++ primes59_8

private theorem primes59_7_eq : primesIn 161601 162971 = primes59_7 := by
  unfold primes59_7
  exact primesIn_join_checked (a := 161601) (b := 161801) (c := 162971)
    (xs := segment59_7) (ys := primes59_8) (by decide) (by decide)
    segment59_7_eq primes59_8_eq

private def primes59_6 : List ℕ := segment59_6 ++ primes59_7

private theorem primes59_6_eq : primesIn 161401 162971 = primes59_6 := by
  unfold primes59_6
  exact primesIn_join_checked (a := 161401) (b := 161601) (c := 162971)
    (xs := segment59_6) (ys := primes59_7) (by decide) (by decide)
    segment59_6_eq primes59_7_eq

private def primes59_5 : List ℕ := segment59_5 ++ primes59_6

private theorem primes59_5_eq : primesIn 161201 162971 = primes59_5 := by
  unfold primes59_5
  exact primesIn_join_checked (a := 161201) (b := 161401) (c := 162971)
    (xs := segment59_5) (ys := primes59_6) (by decide) (by decide)
    segment59_5_eq primes59_6_eq

private def primes59_4 : List ℕ := segment59_4 ++ primes59_5

private theorem primes59_4_eq : primesIn 161001 162971 = primes59_4 := by
  unfold primes59_4
  exact primesIn_join_checked (a := 161001) (b := 161201) (c := 162971)
    (xs := segment59_4) (ys := primes59_5) (by decide) (by decide)
    segment59_4_eq primes59_5_eq

private def primes59_3 : List ℕ := segment59_3 ++ primes59_4

private theorem primes59_3_eq : primesIn 160801 162971 = primes59_3 := by
  unfold primes59_3
  exact primesIn_join_checked (a := 160801) (b := 161001) (c := 162971)
    (xs := segment59_3) (ys := primes59_4) (by decide) (by decide)
    segment59_3_eq primes59_4_eq

private def primes59_2 : List ℕ := segment59_2 ++ primes59_3

private theorem primes59_2_eq : primesIn 160601 162971 = primes59_2 := by
  unfold primes59_2
  exact primesIn_join_checked (a := 160601) (b := 160801) (c := 162971)
    (xs := segment59_2) (ys := primes59_3) (by decide) (by decide)
    segment59_2_eq primes59_3_eq

private def primes59_1 : List ℕ := segment59_1 ++ primes59_2

private theorem primes59_1_eq : primesIn 160401 162971 = primes59_1 := by
  unfold primes59_1
  exact primesIn_join_checked (a := 160401) (b := 160601) (c := 162971)
    (xs := segment59_1) (ys := primes59_2) (by decide) (by decide)
    segment59_1_eq primes59_2_eq

private def primes59_0 : List ℕ := segment59_0 ++ primes59_1

private theorem primes59_0_eq : primesIn 160201 162971 = primes59_0 := by
  unfold primes59_0
  exact primesIn_join_checked (a := 160201) (b := 160401) (c := 162971)
    (xs := segment59_0) (ys := primes59_1) (by decide) (by decide)
    segment59_0_eq primes59_1_eq

private def lengths59 : List ℕ := [3, 1, 2, 3, 1, 3, 4, 1, 1, 1, 2, 2, 1, 1, 3, 1, 7, 2, 3, 2, 1, 1, 3, 2, 3, 1, 1, 1, 3, 2, 1, 2, 1, 1, 2, 5, 1, 2, 1, 5, 1, 1, 2, 2, 1, 2, 4, 1, 2, 2, 4, 2, 3, 1, 4, 2, 1, 1, 2, 1, 1, 1, 10, 1, 2, 4, 3, 2, 4, 4, 2, 1, 1, 2, 1, 1, 2, 8, 1, 1, 2, 2, 1, 2, 1, 2, 4, 3, 1, 3, 2, 2, 4, 3, 5, 3, 7, 2, 3, 2]

theorem clusterBlock59 :
    VerifiedClusterBlock ⟨5700, 160201, some 160183⟩ ⟨5800, 162971, some 162947⟩ := by
  refine ⟨primes59_0, lengths59, primes59_0_eq, ?_, by decide +kernel⟩
  exact (encodedLengths_eq 5700 100 (by decide) (by decide +kernel)).trans (by decide +kernel)
