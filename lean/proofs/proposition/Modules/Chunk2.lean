import Blocks

private def segment10_0 : List ℕ := [23929, 23957, 23971, 23977, 23981, 23993, 24001, 24007, 24019, 24023, 24029, 24043, 24049, 24061, 24071, 24077, 24083, 24091, 24097, 24103, 24107, 24109, 24113, 24121]

private theorem segment10_0_eq : primesIn 23929 24129 = segment10_0 := by decide +kernel

private def segment10_1 : List ℕ := [24133, 24137, 24151, 24169, 24179, 24181, 24197, 24203, 24223, 24229, 24239, 24247, 24251, 24281, 24317]

private theorem segment10_1_eq : primesIn 24129 24329 = segment10_1 := by decide +kernel

private def segment10_2 : List ℕ := [24329, 24337, 24359, 24371, 24373, 24379, 24391, 24407, 24413, 24419, 24421, 24439, 24443, 24469, 24473, 24481, 24499, 24509, 24517, 24527]

private theorem segment10_2_eq : primesIn 24329 24529 = segment10_2 := by decide +kernel

private def segment10_3 : List ℕ := [24533, 24547, 24551, 24571, 24593, 24611, 24623, 24631, 24659, 24671, 24677, 24683, 24691, 24697, 24709]

private theorem segment10_3_eq : primesIn 24529 24729 = segment10_3 := by decide +kernel

private def segment10_4 : List ℕ := [24733, 24749, 24763, 24767, 24781, 24793, 24799, 24809, 24821, 24841, 24847, 24851, 24859, 24877, 24889, 24907, 24917, 24919, 24923]

private theorem segment10_4_eq : primesIn 24729 24929 = segment10_4 := by decide +kernel

private def segment10_5 : List ℕ := [24943, 24953, 24967, 24971, 24977, 24979, 24989, 25013, 25031, 25033, 25037, 25057, 25073, 25087, 25097, 25111, 25117, 25121, 25127]

private theorem segment10_5_eq : primesIn 24929 25129 = segment10_5 := by decide +kernel

private def segment10_6 : List ℕ := [25147, 25153, 25163, 25169, 25171, 25183, 25189, 25219, 25229, 25237, 25243, 25247, 25253, 25261, 25301, 25303, 25307, 25309, 25321]

private theorem segment10_6_eq : primesIn 25129 25329 = segment10_6 := by decide +kernel

private def segment10_7 : List ℕ := [25339, 25343, 25349, 25357, 25367, 25373, 25391, 25409, 25411, 25423, 25439, 25447, 25453, 25457, 25463, 25469, 25471, 25523]

private theorem segment10_7_eq : primesIn 25329 25529 = segment10_7 := by decide +kernel

private def segment10_8 : List ℕ := [25537, 25541, 25561, 25577, 25579, 25583, 25589, 25601, 25603, 25609, 25621, 25633, 25639, 25643, 25657, 25667, 25673, 25679, 25693, 25703, 25717]

private theorem segment10_8_eq : primesIn 25529 25729 = segment10_8 := by decide +kernel

private def segment10_9 : List ℕ := [25733, 25741, 25747, 25759, 25763, 25771, 25793, 25799, 25801, 25819, 25841, 25847, 25849, 25867, 25873, 25889, 25903, 25913, 25919]

private theorem segment10_9_eq : primesIn 25729 25929 = segment10_9 := by decide +kernel

private def segment10_10 : List ℕ := [25931, 25933, 25939, 25943, 25951, 25969, 25981, 25997, 25999, 26003, 26017, 26021, 26029, 26041, 26053, 26083, 26099, 26107, 26111, 26113, 26119]

private theorem segment10_10_eq : primesIn 25929 26129 = segment10_10 := by decide +kernel

private def segment10_11 : List ℕ := [26141, 26153, 26161, 26171, 26177, 26183, 26189, 26203, 26209, 26227, 26237, 26249, 26251, 26261, 26263, 26267, 26293, 26297, 26309, 26317, 26321]

private theorem segment10_11_eq : primesIn 26129 26329 = segment10_11 := by decide +kernel

private def segment10_12 : List ℕ := [26339, 26347, 26357, 26371, 26387, 26393, 26399, 26407, 26417, 26423, 26431, 26437, 26449, 26459, 26479, 26489, 26497, 26501, 26513]

private theorem segment10_12_eq : primesIn 26329 26529 = segment10_12 := by decide +kernel

private def segment10_13 : List ℕ := [26539, 26557, 26561]

private theorem segment10_13_eq : primesIn 26529 26573 = segment10_13 := by decide +kernel

private def primes10_13 : List ℕ := segment10_13

private theorem primes10_13_eq : primesIn 26529 26573 = primes10_13 :=
  segment10_13_eq

private def primes10_12 : List ℕ := segment10_12 ++ primes10_13

private theorem primes10_12_eq : primesIn 26329 26573 = primes10_12 := by
  unfold primes10_12
  exact primesIn_join_checked (a := 26329) (b := 26529) (c := 26573)
    (xs := segment10_12) (ys := primes10_13) (by decide) (by decide)
    segment10_12_eq primes10_13_eq

private def primes10_11 : List ℕ := segment10_11 ++ primes10_12

private theorem primes10_11_eq : primesIn 26129 26573 = primes10_11 := by
  unfold primes10_11
  exact primesIn_join_checked (a := 26129) (b := 26329) (c := 26573)
    (xs := segment10_11) (ys := primes10_12) (by decide) (by decide)
    segment10_11_eq primes10_12_eq

private def primes10_10 : List ℕ := segment10_10 ++ primes10_11

private theorem primes10_10_eq : primesIn 25929 26573 = primes10_10 := by
  unfold primes10_10
  exact primesIn_join_checked (a := 25929) (b := 26129) (c := 26573)
    (xs := segment10_10) (ys := primes10_11) (by decide) (by decide)
    segment10_10_eq primes10_11_eq

private def primes10_9 : List ℕ := segment10_9 ++ primes10_10

private theorem primes10_9_eq : primesIn 25729 26573 = primes10_9 := by
  unfold primes10_9
  exact primesIn_join_checked (a := 25729) (b := 25929) (c := 26573)
    (xs := segment10_9) (ys := primes10_10) (by decide) (by decide)
    segment10_9_eq primes10_10_eq

private def primes10_8 : List ℕ := segment10_8 ++ primes10_9

private theorem primes10_8_eq : primesIn 25529 26573 = primes10_8 := by
  unfold primes10_8
  exact primesIn_join_checked (a := 25529) (b := 25729) (c := 26573)
    (xs := segment10_8) (ys := primes10_9) (by decide) (by decide)
    segment10_8_eq primes10_9_eq

private def primes10_7 : List ℕ := segment10_7 ++ primes10_8

private theorem primes10_7_eq : primesIn 25329 26573 = primes10_7 := by
  unfold primes10_7
  exact primesIn_join_checked (a := 25329) (b := 25529) (c := 26573)
    (xs := segment10_7) (ys := primes10_8) (by decide) (by decide)
    segment10_7_eq primes10_8_eq

private def primes10_6 : List ℕ := segment10_6 ++ primes10_7

private theorem primes10_6_eq : primesIn 25129 26573 = primes10_6 := by
  unfold primes10_6
  exact primesIn_join_checked (a := 25129) (b := 25329) (c := 26573)
    (xs := segment10_6) (ys := primes10_7) (by decide) (by decide)
    segment10_6_eq primes10_7_eq

private def primes10_5 : List ℕ := segment10_5 ++ primes10_6

private theorem primes10_5_eq : primesIn 24929 26573 = primes10_5 := by
  unfold primes10_5
  exact primesIn_join_checked (a := 24929) (b := 25129) (c := 26573)
    (xs := segment10_5) (ys := primes10_6) (by decide) (by decide)
    segment10_5_eq primes10_6_eq

private def primes10_4 : List ℕ := segment10_4 ++ primes10_5

private theorem primes10_4_eq : primesIn 24729 26573 = primes10_4 := by
  unfold primes10_4
  exact primesIn_join_checked (a := 24729) (b := 24929) (c := 26573)
    (xs := segment10_4) (ys := primes10_5) (by decide) (by decide)
    segment10_4_eq primes10_5_eq

private def primes10_3 : List ℕ := segment10_3 ++ primes10_4

private theorem primes10_3_eq : primesIn 24529 26573 = primes10_3 := by
  unfold primes10_3
  exact primesIn_join_checked (a := 24529) (b := 24729) (c := 26573)
    (xs := segment10_3) (ys := primes10_4) (by decide) (by decide)
    segment10_3_eq primes10_4_eq

private def primes10_2 : List ℕ := segment10_2 ++ primes10_3

private theorem primes10_2_eq : primesIn 24329 26573 = primes10_2 := by
  unfold primes10_2
  exact primesIn_join_checked (a := 24329) (b := 24529) (c := 26573)
    (xs := segment10_2) (ys := primes10_3) (by decide) (by decide)
    segment10_2_eq primes10_3_eq

private def primes10_1 : List ℕ := segment10_1 ++ primes10_2

private theorem primes10_1_eq : primesIn 24129 26573 = primes10_1 := by
  unfold primes10_1
  exact primesIn_join_checked (a := 24129) (b := 24329) (c := 26573)
    (xs := segment10_1) (ys := primes10_2) (by decide) (by decide)
    segment10_1_eq primes10_2_eq

private def primes10_0 : List ℕ := segment10_0 ++ primes10_1

private theorem primes10_0_eq : primesIn 23929 26573 = primes10_0 := by
  unfold primes10_0
  exact primesIn_join_checked (a := 23929) (b := 24129) (c := 26573)
    (xs := segment10_0) (ys := primes10_1) (by decide) (by decide)
    segment10_0_eq primes10_1_eq

private def lengths10 : List ℕ := [1, 1, 3, 3, 3, 2, 11, 2, 1, 3, 2, 5, 1, 1, 2, 1, 3, 1, 4, 2, 3, 5, 2, 1, 1, 1, 2, 1, 5, 1, 1, 1, 2, 1, 3, 1, 4, 1, 1, 4, 2, 5, 1, 3, 1, 1, 2, 4, 5, 2, 7, 4, 1, 6, 1, 2, 1, 7, 1, 2, 1, 4, 3, 1, 3, 4, 2, 1, 3, 3, 3, 1, 3, 2, 1, 3, 5, 1, 1, 3, 3, 1, 1, 1, 5, 1, 6, 2, 2, 5, 2, 3, 3, 1, 8, 2, 4, 1, 1, 2]

theorem clusterBlock10 :
    VerifiedClusterBlock ⟨800, 23929, some 23917⟩ ⟨900, 26573, some 26561⟩ := by
  refine ⟨primes10_0, lengths10, primes10_0_eq, ?_, by decide +kernel⟩
  exact (encodedLengths_eq 800 100 (by decide) (by decide +kernel)).trans (by decide +kernel)

private def segment11_0 : List ℕ := [26573, 26591, 26597, 26627, 26633, 26641, 26647, 26669, 26681, 26683, 26687, 26693, 26699, 26701, 26711, 26713, 26717, 26723, 26729, 26731, 26737, 26759]

private theorem segment11_0_eq : primesIn 26573 26773 = segment11_0 := by decide +kernel

private def segment11_1 : List ℕ := [26777, 26783, 26801, 26813, 26821, 26833, 26839, 26849, 26861, 26863, 26879, 26881, 26891, 26893, 26903, 26921, 26927, 26947, 26951, 26953, 26959]

private theorem segment11_1_eq : primesIn 26773 26973 = segment11_1 := by decide +kernel

private def segment11_2 : List ℕ := [26981, 26987, 26993, 27011, 27017, 27031, 27043, 27059, 27061, 27067, 27073, 27077, 27091, 27103, 27107, 27109, 27127, 27143]

private theorem segment11_2_eq : primesIn 26973 27173 = segment11_2 := by decide +kernel

private def segment11_3 : List ℕ := [27179, 27191, 27197, 27211, 27239, 27241, 27253, 27259, 27271, 27277, 27281, 27283, 27299, 27329, 27337, 27361, 27367]

private theorem segment11_3_eq : primesIn 27173 27373 = segment11_3 := by decide +kernel

private def segment11_4 : List ℕ := [27397, 27407, 27409, 27427, 27431, 27437, 27449, 27457, 27479, 27481, 27487, 27509, 27527, 27529, 27539, 27541, 27551]

private theorem segment11_4_eq : primesIn 27373 27573 = segment11_4 := by decide +kernel

private def segment11_5 : List ℕ := [27581, 27583, 27611, 27617, 27631, 27647, 27653, 27673, 27689, 27691, 27697, 27701, 27733, 27737, 27739, 27743, 27749, 27751, 27763, 27767]

private theorem segment11_5_eq : primesIn 27573 27773 = segment11_5 := by decide +kernel

private def segment11_6 : List ℕ := [27773, 27779, 27791, 27793, 27799, 27803, 27809, 27817, 27823, 27827, 27847, 27851, 27883, 27893, 27901, 27917, 27919, 27941, 27943, 27947, 27953, 27961, 27967]

private theorem segment11_6_eq : primesIn 27773 27973 = segment11_6 := by decide +kernel

private def segment11_7 : List ℕ := [27983, 27997, 28001, 28019, 28027, 28031, 28051, 28057, 28069, 28081, 28087, 28097, 28099, 28109, 28111, 28123, 28151, 28163]

private theorem segment11_7_eq : primesIn 27973 28173 = segment11_7 := by decide +kernel

private def segment11_8 : List ℕ := [28181, 28183, 28201, 28211, 28219, 28229, 28277, 28279, 28283, 28289, 28297, 28307, 28309, 28319, 28349, 28351]

private theorem segment11_8_eq : primesIn 28173 28373 = segment11_8 := by decide +kernel

private def segment11_9 : List ℕ := [28387, 28393, 28403, 28409, 28411, 28429, 28433, 28439, 28447, 28463, 28477, 28493, 28499, 28513, 28517, 28537, 28541, 28547, 28549, 28559, 28571]

private theorem segment11_9_eq : primesIn 28373 28573 = segment11_9 := by decide +kernel

private def segment11_10 : List ℕ := [28573, 28579, 28591, 28597, 28603, 28607, 28619, 28621, 28627, 28631, 28643, 28649, 28657, 28661, 28663, 28669, 28687, 28697, 28703, 28711, 28723, 28729, 28751, 28753, 28759, 28771]

private theorem segment11_10_eq : primesIn 28573 28773 = segment11_10 := by decide +kernel

private def segment11_11 : List ℕ := [28789, 28793, 28807, 28813, 28817, 28837, 28843, 28859, 28867, 28871, 28879, 28901, 28909, 28921, 28927, 28933, 28949, 28961]

private theorem segment11_11_eq : primesIn 28773 28973 = segment11_11 := by decide +kernel

private def segment11_12 : List ℕ := [28979, 29009, 29017, 29021, 29023, 29027, 29033, 29059, 29063, 29077, 29101, 29123, 29129, 29131, 29137, 29147, 29153, 29167]

private theorem segment11_12_eq : primesIn 28973 29173 = segment11_12 := by decide +kernel

private def segment11_13 : List ℕ := [29173, 29179, 29191, 29201, 29207, 29209, 29221, 29231, 29243, 29251, 29269, 29287, 29297, 29303, 29311, 29327, 29333, 29339, 29347]

private theorem segment11_13_eq : primesIn 29173 29363 = segment11_13 := by decide +kernel

private def primes11_13 : List ℕ := segment11_13

private theorem primes11_13_eq : primesIn 29173 29363 = primes11_13 :=
  segment11_13_eq

private def primes11_12 : List ℕ := segment11_12 ++ primes11_13

private theorem primes11_12_eq : primesIn 28973 29363 = primes11_12 := by
  unfold primes11_12
  exact primesIn_join_checked (a := 28973) (b := 29173) (c := 29363)
    (xs := segment11_12) (ys := primes11_13) (by decide) (by decide)
    segment11_12_eq primes11_13_eq

private def primes11_11 : List ℕ := segment11_11 ++ primes11_12

private theorem primes11_11_eq : primesIn 28773 29363 = primes11_11 := by
  unfold primes11_11
  exact primesIn_join_checked (a := 28773) (b := 28973) (c := 29363)
    (xs := segment11_11) (ys := primes11_12) (by decide) (by decide)
    segment11_11_eq primes11_12_eq

private def primes11_10 : List ℕ := segment11_10 ++ primes11_11

private theorem primes11_10_eq : primesIn 28573 29363 = primes11_10 := by
  unfold primes11_10
  exact primesIn_join_checked (a := 28573) (b := 28773) (c := 29363)
    (xs := segment11_10) (ys := primes11_11) (by decide) (by decide)
    segment11_10_eq primes11_11_eq

private def primes11_9 : List ℕ := segment11_9 ++ primes11_10

private theorem primes11_9_eq : primesIn 28373 29363 = primes11_9 := by
  unfold primes11_9
  exact primesIn_join_checked (a := 28373) (b := 28573) (c := 29363)
    (xs := segment11_9) (ys := primes11_10) (by decide) (by decide)
    segment11_9_eq primes11_10_eq

private def primes11_8 : List ℕ := segment11_8 ++ primes11_9

private theorem primes11_8_eq : primesIn 28173 29363 = primes11_8 := by
  unfold primes11_8
  exact primesIn_join_checked (a := 28173) (b := 28373) (c := 29363)
    (xs := segment11_8) (ys := primes11_9) (by decide) (by decide)
    segment11_8_eq primes11_9_eq

private def primes11_7 : List ℕ := segment11_7 ++ primes11_8

private theorem primes11_7_eq : primesIn 27973 29363 = primes11_7 := by
  unfold primes11_7
  exact primesIn_join_checked (a := 27973) (b := 28173) (c := 29363)
    (xs := segment11_7) (ys := primes11_8) (by decide) (by decide)
    segment11_7_eq primes11_8_eq

private def primes11_6 : List ℕ := segment11_6 ++ primes11_7

private theorem primes11_6_eq : primesIn 27773 29363 = primes11_6 := by
  unfold primes11_6
  exact primesIn_join_checked (a := 27773) (b := 27973) (c := 29363)
    (xs := segment11_6) (ys := primes11_7) (by decide) (by decide)
    segment11_6_eq primes11_7_eq

private def primes11_5 : List ℕ := segment11_5 ++ primes11_6

private theorem primes11_5_eq : primesIn 27573 29363 = primes11_5 := by
  unfold primes11_5
  exact primesIn_join_checked (a := 27573) (b := 27773) (c := 29363)
    (xs := segment11_5) (ys := primes11_6) (by decide) (by decide)
    segment11_5_eq primes11_6_eq

private def primes11_4 : List ℕ := segment11_4 ++ primes11_5

private theorem primes11_4_eq : primesIn 27373 29363 = primes11_4 := by
  unfold primes11_4
  exact primesIn_join_checked (a := 27373) (b := 27573) (c := 29363)
    (xs := segment11_4) (ys := primes11_5) (by decide) (by decide)
    segment11_4_eq primes11_5_eq

private def primes11_3 : List ℕ := segment11_3 ++ primes11_4

private theorem primes11_3_eq : primesIn 27173 29363 = primes11_3 := by
  unfold primes11_3
  exact primesIn_join_checked (a := 27173) (b := 27373) (c := 29363)
    (xs := segment11_3) (ys := primes11_4) (by decide) (by decide)
    segment11_3_eq primes11_4_eq

private def primes11_2 : List ℕ := segment11_2 ++ primes11_3

private theorem primes11_2_eq : primesIn 26973 29363 = primes11_2 := by
  unfold primes11_2
  exact primesIn_join_checked (a := 26973) (b := 27173) (c := 29363)
    (xs := segment11_2) (ys := primes11_3) (by decide) (by decide)
    segment11_2_eq primes11_3_eq

private def primes11_1 : List ℕ := segment11_1 ++ primes11_2

private theorem primes11_1_eq : primesIn 26773 29363 = primes11_1 := by
  unfold primes11_1
  exact primesIn_join_checked (a := 26773) (b := 26973) (c := 29363)
    (xs := segment11_1) (ys := primes11_2) (by decide) (by decide)
    segment11_1_eq primes11_2_eq

private def primes11_0 : List ℕ := segment11_0 ++ primes11_1

private theorem primes11_0_eq : primesIn 26573 29363 = primes11_0 := by
  unfold primes11_0
  exact primesIn_join_checked (a := 26573) (b := 26773) (c := 29363)
    (xs := segment11_0) (ys := primes11_1) (by decide) (by decide)
    segment11_0_eq primes11_1_eq

private def lengths11 : List ℕ := [1, 2, 4, 1, 13, 1, 2, 1, 2, 3, 2, 5, 2, 4, 3, 2, 1, 1, 5, 1, 3, 1, 1, 1, 2, 1, 2, 2, 4, 1, 2, 2, 3, 3, 2, 3, 1, 5, 2, 2, 1, 2, 1, 4, 6, 4, 8, 2, 3, 2, 6, 1, 2, 3, 2, 1, 6, 1, 1, 1, 2, 4, 8, 2, 5, 4, 1, 1, 2, 2, 5, 3, 4, 4, 6, 4, 2, 3, 1, 2, 3, 2, 4, 2, 3, 1, 1, 1, 6, 2, 1, 1, 6, 3, 4, 2, 2, 1, 4, 4]

theorem clusterBlock11 :
    VerifiedClusterBlock ⟨900, 26573, some 26561⟩ ⟨1000, 29363, some 29347⟩ := by
  refine ⟨primes11_0, lengths11, primes11_0_eq, ?_, by decide +kernel⟩
  exact (encodedLengths_eq 900 100 (by decide) (by decide +kernel)).trans (by decide +kernel)

private def segment12_0 : List ℕ := [29363, 29383, 29387, 29389, 29399, 29401, 29411, 29423, 29429, 29437, 29443, 29453, 29473, 29483, 29501, 29527, 29531, 29537]

private theorem segment12_0_eq : primesIn 29363 29563 = segment12_0 := by decide +kernel

private def segment12_1 : List ℕ := [29567, 29569, 29573, 29581, 29587, 29599, 29611, 29629, 29633, 29641, 29663, 29669, 29671, 29683, 29717, 29723, 29741, 29753, 29759, 29761]

private theorem segment12_1_eq : primesIn 29563 29763 = segment12_1 := by decide +kernel

private def segment12_2 : List ℕ := [29789, 29803, 29819, 29833, 29837, 29851, 29863, 29867, 29873, 29879, 29881, 29917, 29921, 29927, 29947, 29959]

private theorem segment12_2_eq : primesIn 29763 29963 = segment12_2 := by decide +kernel

private def segment12_3 : List ℕ := [29983, 29989, 30011, 30013, 30029, 30047, 30059, 30071, 30089, 30091, 30097, 30103, 30109, 30113, 30119, 30133, 30137, 30139, 30161]

private theorem segment12_3_eq : primesIn 29963 30163 = segment12_3 := by decide +kernel

private def segment12_4 : List ℕ := [30169, 30181, 30187, 30197, 30203, 30211, 30223, 30241, 30253, 30259, 30269, 30271, 30293, 30307, 30313, 30319, 30323, 30341, 30347]

private theorem segment12_4_eq : primesIn 30163 30363 = segment12_4 := by decide +kernel

private def segment12_5 : List ℕ := [30367, 30389, 30391, 30403, 30427, 30431, 30449, 30467, 30469, 30491, 30493, 30497, 30509, 30517, 30529, 30539, 30553, 30557, 30559]

private theorem segment12_5_eq : primesIn 30363 30563 = segment12_5 := by decide +kernel

private def segment12_6 : List ℕ := [30577, 30593, 30631, 30637, 30643, 30649, 30661, 30671, 30677, 30689, 30697, 30703, 30707, 30713, 30727, 30757]

private theorem segment12_6_eq : primesIn 30563 30763 = segment12_6 := by decide +kernel

private def segment12_7 : List ℕ := [30763, 30773, 30781, 30803, 30809, 30817, 30829, 30839, 30841, 30851, 30853, 30859, 30869, 30871, 30881, 30893, 30911, 30931, 30937, 30941, 30949]

private theorem segment12_7_eq : primesIn 30763 30963 = segment12_7 := by decide +kernel

private def segment12_8 : List ℕ := [30971, 30977, 30983, 31013, 31019, 31033, 31039, 31051, 31063, 31069, 31079, 31081, 31091, 31121, 31123, 31139, 31147, 31151, 31153, 31159]

private theorem segment12_8_eq : primesIn 30963 31163 = segment12_8 := by decide +kernel

private def segment12_9 : List ℕ := [31177, 31181, 31183, 31189, 31193, 31219, 31223, 31231, 31237, 31247, 31249, 31253, 31259, 31267, 31271, 31277, 31307, 31319, 31321, 31327, 31333, 31337, 31357]

private theorem segment12_9_eq : primesIn 31163 31363 = segment12_9 := by decide +kernel

private def segment12_10 : List ℕ := [31379, 31387, 31391, 31393, 31397, 31469, 31477, 31481, 31489, 31511, 31513, 31517, 31531, 31541, 31543, 31547]

private theorem segment12_10_eq : primesIn 31363 31563 = segment12_10 := by decide +kernel

private def segment12_11 : List ℕ := [31567, 31573, 31583, 31601, 31607, 31627, 31643, 31649, 31657, 31663, 31667, 31687, 31699, 31721, 31723, 31727, 31729, 31741, 31751]

private theorem segment12_11_eq : primesIn 31563 31763 = segment12_11 := by decide +kernel

private def segment12_12 : List ℕ := [31769, 31771, 31793, 31799, 31817, 31847, 31849, 31859, 31873, 31883, 31891, 31907, 31957]

private theorem segment12_12_eq : primesIn 31763 31963 = segment12_12 := by decide +kernel

private def segment12_13 : List ℕ := [31963, 31973, 31981, 31991, 32003, 32009, 32027, 32029, 32051, 32057, 32059, 32063, 32069, 32077, 32083, 32089, 32099, 32117, 32119, 32141, 32143, 32159]

private theorem segment12_13_eq : primesIn 31963 32163 = segment12_13 := by decide +kernel

private def segment12_14 : List ℕ := [32173, 32183, 32189, 32191]

private theorem segment12_14_eq : primesIn 32163 32203 = segment12_14 := by decide +kernel

private def primes12_14 : List ℕ := segment12_14

private theorem primes12_14_eq : primesIn 32163 32203 = primes12_14 :=
  segment12_14_eq

private def primes12_13 : List ℕ := segment12_13 ++ primes12_14

private theorem primes12_13_eq : primesIn 31963 32203 = primes12_13 := by
  unfold primes12_13
  exact primesIn_join_checked (a := 31963) (b := 32163) (c := 32203)
    (xs := segment12_13) (ys := primes12_14) (by decide) (by decide)
    segment12_13_eq primes12_14_eq

private def primes12_12 : List ℕ := segment12_12 ++ primes12_13

private theorem primes12_12_eq : primesIn 31763 32203 = primes12_12 := by
  unfold primes12_12
  exact primesIn_join_checked (a := 31763) (b := 31963) (c := 32203)
    (xs := segment12_12) (ys := primes12_13) (by decide) (by decide)
    segment12_12_eq primes12_13_eq

private def primes12_11 : List ℕ := segment12_11 ++ primes12_12

private theorem primes12_11_eq : primesIn 31563 32203 = primes12_11 := by
  unfold primes12_11
  exact primesIn_join_checked (a := 31563) (b := 31763) (c := 32203)
    (xs := segment12_11) (ys := primes12_12) (by decide) (by decide)
    segment12_11_eq primes12_12_eq

private def primes12_10 : List ℕ := segment12_10 ++ primes12_11

private theorem primes12_10_eq : primesIn 31363 32203 = primes12_10 := by
  unfold primes12_10
  exact primesIn_join_checked (a := 31363) (b := 31563) (c := 32203)
    (xs := segment12_10) (ys := primes12_11) (by decide) (by decide)
    segment12_10_eq primes12_11_eq

private def primes12_9 : List ℕ := segment12_9 ++ primes12_10

private theorem primes12_9_eq : primesIn 31163 32203 = primes12_9 := by
  unfold primes12_9
  exact primesIn_join_checked (a := 31163) (b := 31363) (c := 32203)
    (xs := segment12_9) (ys := primes12_10) (by decide) (by decide)
    segment12_9_eq primes12_10_eq

private def primes12_8 : List ℕ := segment12_8 ++ primes12_9

private theorem primes12_8_eq : primesIn 30963 32203 = primes12_8 := by
  unfold primes12_8
  exact primesIn_join_checked (a := 30963) (b := 31163) (c := 32203)
    (xs := segment12_8) (ys := primes12_9) (by decide) (by decide)
    segment12_8_eq primes12_9_eq

private def primes12_7 : List ℕ := segment12_7 ++ primes12_8

private theorem primes12_7_eq : primesIn 30763 32203 = primes12_7 := by
  unfold primes12_7
  exact primesIn_join_checked (a := 30763) (b := 30963) (c := 32203)
    (xs := segment12_7) (ys := primes12_8) (by decide) (by decide)
    segment12_7_eq primes12_8_eq

private def primes12_6 : List ℕ := segment12_6 ++ primes12_7

private theorem primes12_6_eq : primesIn 30563 32203 = primes12_6 := by
  unfold primes12_6
  exact primesIn_join_checked (a := 30563) (b := 30763) (c := 32203)
    (xs := segment12_6) (ys := primes12_7) (by decide) (by decide)
    segment12_6_eq primes12_7_eq

private def primes12_5 : List ℕ := segment12_5 ++ primes12_6

private theorem primes12_5_eq : primesIn 30363 32203 = primes12_5 := by
  unfold primes12_5
  exact primesIn_join_checked (a := 30363) (b := 30563) (c := 32203)
    (xs := segment12_5) (ys := primes12_6) (by decide) (by decide)
    segment12_5_eq primes12_6_eq

private def primes12_4 : List ℕ := segment12_4 ++ primes12_5

private theorem primes12_4_eq : primesIn 30163 32203 = primes12_4 := by
  unfold primes12_4
  exact primesIn_join_checked (a := 30163) (b := 30363) (c := 32203)
    (xs := segment12_4) (ys := primes12_5) (by decide) (by decide)
    segment12_4_eq primes12_5_eq

private def primes12_3 : List ℕ := segment12_3 ++ primes12_4

private theorem primes12_3_eq : primesIn 29963 32203 = primes12_3 := by
  unfold primes12_3
  exact primesIn_join_checked (a := 29963) (b := 30163) (c := 32203)
    (xs := segment12_3) (ys := primes12_4) (by decide) (by decide)
    segment12_3_eq primes12_4_eq

private def primes12_2 : List ℕ := segment12_2 ++ primes12_3

private theorem primes12_2_eq : primesIn 29763 32203 = primes12_2 := by
  unfold primes12_2
  exact primesIn_join_checked (a := 29763) (b := 29963) (c := 32203)
    (xs := segment12_2) (ys := primes12_3) (by decide) (by decide)
    segment12_2_eq primes12_3_eq

private def primes12_1 : List ℕ := segment12_1 ++ primes12_2

private theorem primes12_1_eq : primesIn 29563 32203 = primes12_1 := by
  unfold primes12_1
  exact primesIn_join_checked (a := 29563) (b := 29763) (c := 32203)
    (xs := segment12_1) (ys := primes12_2) (by decide) (by decide)
    segment12_1_eq primes12_2_eq

private def primes12_0 : List ℕ := segment12_0 ++ primes12_1

private theorem primes12_0_eq : primesIn 29363 32203 = primes12_0 := by
  unfold primes12_0
  exact primesIn_join_checked (a := 29363) (b := 29563) (c := 32203)
    (xs := segment12_0) (ys := primes12_1) (by decide) (by decide)
    segment12_0_eq primes12_1_eq

private def lengths12 : List ℕ := [1, 6, 5, 2, 1, 3, 5, 1, 1, 3, 3, 1, 2, 1, 3, 1, 1, 1, 2, 1, 5, 3, 1, 1, 2, 2, 1, 1, 1, 1, 7, 3, 2, 5, 1, 1, 4, 1, 4, 2, 1, 2, 1, 2, 1, 2, 3, 2, 2, 3, 1, 1, 4, 3, 5, 1, 4, 3, 9, 1, 1, 4, 3, 2, 2, 1, 5, 2, 5, 5, 11, 1, 5, 1, 5, 4, 3, 4, 3, 2, 1, 5, 1, 1, 4, 2, 2, 2, 1, 3, 3, 1, 5, 2, 2, 9, 2, 2, 1, 4]

theorem clusterBlock12 :
    VerifiedClusterBlock ⟨1000, 29363, some 29347⟩ ⟨1100, 32203, some 32191⟩ := by
  refine ⟨primes12_0, lengths12, primes12_0_eq, ?_, by decide +kernel⟩
  exact (encodedLengths_eq 1000 100 (by decide) (by decide +kernel)).trans (by decide +kernel)

private def segment13_0 : List ℕ := [32203, 32213, 32233, 32237, 32251, 32257, 32261, 32297, 32299, 32303, 32309, 32321, 32323, 32327, 32341, 32353, 32359, 32363, 32369, 32371, 32377, 32381, 32401]

private theorem segment13_0_eq : primesIn 32203 32403 = segment13_0 := by decide +kernel

private def segment13_1 : List ℕ := [32411, 32413, 32423, 32429, 32441, 32443, 32467, 32479, 32491, 32497, 32503, 32507, 32531, 32533, 32537, 32561, 32563, 32569, 32573, 32579, 32587]

private theorem segment13_1_eq : primesIn 32403 32603 = segment13_1 := by decide +kernel

private def segment13_2 : List ℕ := [32603, 32609, 32611, 32621, 32633, 32647, 32653, 32687, 32693, 32707, 32713, 32717, 32719, 32749, 32771, 32779, 32783, 32789, 32797, 32801]

private theorem segment13_2_eq : primesIn 32603 32803 = segment13_2 := by decide +kernel

private def segment13_3 : List ℕ := [32803, 32831, 32833, 32839, 32843, 32869, 32887, 32909, 32911, 32917, 32933, 32939, 32941, 32957, 32969, 32971, 32983, 32987, 32993, 32999]

private theorem segment13_3_eq : primesIn 32803 33003 = segment13_3 := by decide +kernel

private def segment13_4 : List ℕ := [33013, 33023, 33029, 33037, 33049, 33053, 33071, 33073, 33083, 33091, 33107, 33113, 33119, 33149, 33151, 33161, 33179, 33181, 33191, 33199]

private theorem segment13_4_eq : primesIn 33003 33203 = segment13_4 := by decide +kernel

private def segment13_5 : List ℕ := [33203, 33211, 33223, 33247, 33287, 33289, 33301, 33311, 33317, 33329, 33331, 33343, 33347, 33349, 33353, 33359, 33377, 33391]

private theorem segment13_5_eq : primesIn 33203 33403 = segment13_5 := by decide +kernel

private def segment13_6 : List ℕ := [33403, 33409, 33413, 33427, 33457, 33461, 33469, 33479, 33487, 33493, 33503, 33521, 33529, 33533, 33547, 33563, 33569, 33577, 33581, 33587, 33589, 33599, 33601]

private theorem segment13_6_eq : primesIn 33403 33603 = segment13_6 := by decide +kernel

private def segment13_7 : List ℕ := [33613, 33617, 33619, 33623, 33629, 33637, 33641, 33647, 33679, 33703, 33713, 33721, 33739, 33749, 33751, 33757, 33767, 33769, 33773, 33791, 33797]

private theorem segment13_7_eq : primesIn 33603 33803 = segment13_7 := by decide +kernel

private def segment13_8 : List ℕ := [33809, 33811, 33827, 33829, 33851, 33857, 33863, 33871, 33889, 33893, 33911, 33923, 33931, 33937, 33941, 33961, 33967, 33997]

private theorem segment13_8_eq : primesIn 33803 34003 = segment13_8 := by decide +kernel

private def segment13_9 : List ℕ := [34019, 34031, 34033, 34039, 34057, 34061, 34123, 34127, 34129, 34141, 34147, 34157, 34159, 34171, 34183]

private theorem segment13_9_eq : primesIn 34003 34203 = segment13_9 := by decide +kernel

private def segment13_10 : List ℕ := [34211, 34213, 34217, 34231, 34253, 34259, 34261, 34267, 34273, 34283, 34297, 34301, 34303, 34313, 34319, 34327, 34337, 34351, 34361, 34367, 34369, 34381]

private theorem segment13_10_eq : primesIn 34203 34403 = segment13_10 := by decide +kernel

private def segment13_11 : List ℕ := [34403, 34421, 34429, 34439, 34457, 34469, 34471, 34483, 34487, 34499, 34501, 34511, 34513, 34519, 34537, 34543, 34549, 34583, 34589, 34591]

private theorem segment13_11_eq : primesIn 34403 34603 = segment13_11 := by decide +kernel

private def segment13_12 : List ℕ := [34603, 34607, 34613, 34631, 34649, 34651, 34667, 34673, 34679, 34687, 34693, 34703, 34721, 34729, 34739, 34747, 34757, 34759, 34763, 34781]

private theorem segment13_12_eq : primesIn 34603 34803 = segment13_12 := by decide +kernel

private def segment13_13 : List ℕ := [34807, 34819, 34841, 34843, 34847, 34849, 34871, 34877, 34883, 34897, 34913, 34919, 34939, 34949, 34961, 34963, 34981]

private theorem segment13_13_eq : primesIn 34803 35003 = segment13_13 := by decide +kernel

private def segment13_14 : List ℕ := [35023, 35027, 35051, 35053, 35059, 35069]

private theorem segment13_14_eq : primesIn 35003 35081 = segment13_14 := by decide +kernel

private def primes13_14 : List ℕ := segment13_14

private theorem primes13_14_eq : primesIn 35003 35081 = primes13_14 :=
  segment13_14_eq

private def primes13_13 : List ℕ := segment13_13 ++ primes13_14

private theorem primes13_13_eq : primesIn 34803 35081 = primes13_13 := by
  unfold primes13_13
  exact primesIn_join_checked (a := 34803) (b := 35003) (c := 35081)
    (xs := segment13_13) (ys := primes13_14) (by decide) (by decide)
    segment13_13_eq primes13_14_eq

private def primes13_12 : List ℕ := segment13_12 ++ primes13_13

private theorem primes13_12_eq : primesIn 34603 35081 = primes13_12 := by
  unfold primes13_12
  exact primesIn_join_checked (a := 34603) (b := 34803) (c := 35081)
    (xs := segment13_12) (ys := primes13_13) (by decide) (by decide)
    segment13_12_eq primes13_13_eq

private def primes13_11 : List ℕ := segment13_11 ++ primes13_12

private theorem primes13_11_eq : primesIn 34403 35081 = primes13_11 := by
  unfold primes13_11
  exact primesIn_join_checked (a := 34403) (b := 34603) (c := 35081)
    (xs := segment13_11) (ys := primes13_12) (by decide) (by decide)
    segment13_11_eq primes13_12_eq

private def primes13_10 : List ℕ := segment13_10 ++ primes13_11

private theorem primes13_10_eq : primesIn 34203 35081 = primes13_10 := by
  unfold primes13_10
  exact primesIn_join_checked (a := 34203) (b := 34403) (c := 35081)
    (xs := segment13_10) (ys := primes13_11) (by decide) (by decide)
    segment13_10_eq primes13_11_eq

private def primes13_9 : List ℕ := segment13_9 ++ primes13_10

private theorem primes13_9_eq : primesIn 34003 35081 = primes13_9 := by
  unfold primes13_9
  exact primesIn_join_checked (a := 34003) (b := 34203) (c := 35081)
    (xs := segment13_9) (ys := primes13_10) (by decide) (by decide)
    segment13_9_eq primes13_10_eq

private def primes13_8 : List ℕ := segment13_8 ++ primes13_9

private theorem primes13_8_eq : primesIn 33803 35081 = primes13_8 := by
  unfold primes13_8
  exact primesIn_join_checked (a := 33803) (b := 34003) (c := 35081)
    (xs := segment13_8) (ys := primes13_9) (by decide) (by decide)
    segment13_8_eq primes13_9_eq

private def primes13_7 : List ℕ := segment13_7 ++ primes13_8

private theorem primes13_7_eq : primesIn 33603 35081 = primes13_7 := by
  unfold primes13_7
  exact primesIn_join_checked (a := 33603) (b := 33803) (c := 35081)
    (xs := segment13_7) (ys := primes13_8) (by decide) (by decide)
    segment13_7_eq primes13_8_eq

private def primes13_6 : List ℕ := segment13_6 ++ primes13_7

private theorem primes13_6_eq : primesIn 33403 35081 = primes13_6 := by
  unfold primes13_6
  exact primesIn_join_checked (a := 33403) (b := 33603) (c := 35081)
    (xs := segment13_6) (ys := primes13_7) (by decide) (by decide)
    segment13_6_eq primes13_7_eq

private def primes13_5 : List ℕ := segment13_5 ++ primes13_6

private theorem primes13_5_eq : primesIn 33203 35081 = primes13_5 := by
  unfold primes13_5
  exact primesIn_join_checked (a := 33203) (b := 33403) (c := 35081)
    (xs := segment13_5) (ys := primes13_6) (by decide) (by decide)
    segment13_5_eq primes13_6_eq

private def primes13_4 : List ℕ := segment13_4 ++ primes13_5

private theorem primes13_4_eq : primesIn 33003 35081 = primes13_4 := by
  unfold primes13_4
  exact primesIn_join_checked (a := 33003) (b := 33203) (c := 35081)
    (xs := segment13_4) (ys := primes13_5) (by decide) (by decide)
    segment13_4_eq primes13_5_eq

private def primes13_3 : List ℕ := segment13_3 ++ primes13_4

private theorem primes13_3_eq : primesIn 32803 35081 = primes13_3 := by
  unfold primes13_3
  exact primesIn_join_checked (a := 32803) (b := 33003) (c := 35081)
    (xs := segment13_3) (ys := primes13_4) (by decide) (by decide)
    segment13_3_eq primes13_4_eq

private def primes13_2 : List ℕ := segment13_2 ++ primes13_3

private theorem primes13_2_eq : primesIn 32603 35081 = primes13_2 := by
  unfold primes13_2
  exact primesIn_join_checked (a := 32603) (b := 32803) (c := 35081)
    (xs := segment13_2) (ys := primes13_3) (by decide) (by decide)
    segment13_2_eq primes13_3_eq

private def primes13_1 : List ℕ := segment13_1 ++ primes13_2

private theorem primes13_1_eq : primesIn 32403 35081 = primes13_1 := by
  unfold primes13_1
  exact primesIn_join_checked (a := 32403) (b := 32603) (c := 35081)
    (xs := segment13_1) (ys := primes13_2) (by decide) (by decide)
    segment13_1_eq primes13_2_eq

private def primes13_0 : List ℕ := segment13_0 ++ primes13_1

private theorem primes13_0_eq : primesIn 32203 35081 = primes13_0 := by
  unfold primes13_0
  exact primesIn_join_checked (a := 32203) (b := 32403) (c := 35081)
    (xs := segment13_0) (ys := primes13_1) (by decide) (by decide)
    segment13_0_eq primes13_1_eq

private def lengths13 : List ℕ := [2, 2, 3, 4, 3, 1, 7, 5, 2, 1, 1, 4, 3, 6, 4, 1, 2, 2, 4, 1, 7, 4, 1, 1, 3, 3, 1, 2, 4, 4, 2, 4, 3, 3, 6, 1, 1, 2, 3, 2, 5, 1, 1, 3, 1, 7, 3, 1, 8, 8, 1, 3, 7, 2, 2, 2, 4, 2, 1, 4, 2, 1, 1, 3, 2, 3, 4, 1, 1, 3, 1, 6, 7, 4, 1, 1, 3, 1, 2, 2, 5, 3, 3, 3, 1, 2, 6, 7, 1, 1, 1, 4, 3, 1, 2, 2, 2, 1, 2, 4]

theorem clusterBlock13 :
    VerifiedClusterBlock ⟨1100, 32203, some 32191⟩ ⟨1200, 35081, some 35069⟩ := by
  refine ⟨primes13_0, lengths13, primes13_0_eq, ?_, by decide +kernel⟩
  exact (encodedLengths_eq 1100 100 (by decide) (by decide +kernel)).trans (by decide +kernel)

private def segment14_0 : List ℕ := [35081, 35083, 35089, 35099, 35107, 35111, 35117, 35129, 35141, 35149, 35153, 35159, 35171, 35201, 35221, 35227, 35251, 35257, 35267, 35279]

private theorem segment14_0_eq : primesIn 35081 35281 = segment14_0 := by decide +kernel

private def segment14_1 : List ℕ := [35281, 35291, 35311, 35317, 35323, 35327, 35339, 35353, 35363, 35381, 35393, 35401, 35407, 35419, 35423, 35437, 35447, 35449, 35461]

private theorem segment14_1_eq : primesIn 35281 35481 = segment14_1 := by decide +kernel

private def segment14_2 : List ℕ := [35491, 35507, 35509, 35521, 35527, 35531, 35533, 35537, 35543, 35569, 35573, 35591, 35593, 35597, 35603, 35617, 35671, 35677]

private theorem segment14_2_eq : primesIn 35481 35681 = segment14_2 := by decide +kernel

private def segment14_3 : List ℕ := [35729, 35731, 35747, 35753, 35759, 35771, 35797, 35801, 35803, 35809, 35831, 35837, 35839, 35851, 35863, 35869, 35879]

private theorem segment14_3_eq : primesIn 35681 35881 = segment14_3 := by decide +kernel

private def segment14_4 : List ℕ := [35897, 35899, 35911, 35923, 35933, 35951, 35963, 35969, 35977, 35983, 35993, 35999, 36007, 36011, 36013, 36017, 36037, 36061, 36067, 36073]

private theorem segment14_4_eq : primesIn 35881 36081 = segment14_4 := by decide +kernel

private def segment14_5 : List ℕ := [36083, 36097, 36107, 36109, 36131, 36137, 36151, 36161, 36187, 36191, 36209, 36217, 36229, 36241, 36251, 36263, 36269, 36277]

private theorem segment14_5_eq : primesIn 36081 36281 = segment14_5 := by decide +kernel

private def segment14_6 : List ℕ := [36293, 36299, 36307, 36313, 36319, 36341, 36343, 36353, 36373, 36383, 36389, 36433, 36451, 36457, 36467, 36469, 36473, 36479]

private theorem segment14_6_eq : primesIn 36281 36481 = segment14_6 := by decide +kernel

private def segment14_7 : List ℕ := [36493, 36497, 36523, 36527, 36529, 36541, 36551, 36559, 36563, 36571, 36583, 36587, 36599, 36607, 36629, 36637, 36643, 36653, 36671, 36677]

private theorem segment14_7_eq : primesIn 36481 36681 = segment14_7 := by decide +kernel

private def segment14_8 : List ℕ := [36683, 36691, 36697, 36709, 36713, 36721, 36739, 36749, 36761, 36767, 36779, 36781, 36787, 36791, 36793, 36809, 36821, 36833, 36847, 36857, 36871, 36877]

private theorem segment14_8_eq : primesIn 36681 36881 = segment14_8 := by decide +kernel

private def segment14_9 : List ℕ := [36887, 36899, 36901, 36913, 36919, 36923, 36929, 36931, 36943, 36947, 36973, 36979, 36997, 37003, 37013, 37019, 37021, 37039, 37049, 37057, 37061]

private theorem segment14_9_eq : primesIn 36881 37081 = segment14_9 := by decide +kernel

private def segment14_10 : List ℕ := [37087, 37097, 37117, 37123, 37139, 37159, 37171, 37181, 37189, 37199, 37201, 37217, 37223, 37243, 37253, 37273, 37277]

private theorem segment14_10_eq : primesIn 37081 37281 = segment14_10 := by decide +kernel

private def segment14_11 : List ℕ := [37307, 37309, 37313, 37321, 37337, 37339, 37357, 37361, 37363, 37369, 37379, 37397, 37409, 37423, 37441, 37447, 37463]

private theorem segment14_11_eq : primesIn 37281 37481 = segment14_11 := by decide +kernel

private def segment14_12 : List ℕ := [37483, 37489, 37493, 37501, 37507, 37511, 37517, 37529, 37537, 37547, 37549, 37561, 37567, 37571, 37573, 37579, 37589, 37591, 37607, 37619, 37633, 37643, 37649, 37657, 37663]

private theorem segment14_12_eq : primesIn 37481 37681 = segment14_12 := by decide +kernel

private def segment14_13 : List ℕ := [37691, 37693, 37699, 37717, 37747, 37781, 37783, 37799, 37811, 37813]

private theorem segment14_13_eq : primesIn 37681 37831 = segment14_13 := by decide +kernel

private def primes14_13 : List ℕ := segment14_13

private theorem primes14_13_eq : primesIn 37681 37831 = primes14_13 :=
  segment14_13_eq

private def primes14_12 : List ℕ := segment14_12 ++ primes14_13

private theorem primes14_12_eq : primesIn 37481 37831 = primes14_12 := by
  unfold primes14_12
  exact primesIn_join_checked (a := 37481) (b := 37681) (c := 37831)
    (xs := segment14_12) (ys := primes14_13) (by decide) (by decide)
    segment14_12_eq primes14_13_eq

private def primes14_11 : List ℕ := segment14_11 ++ primes14_12

private theorem primes14_11_eq : primesIn 37281 37831 = primes14_11 := by
  unfold primes14_11
  exact primesIn_join_checked (a := 37281) (b := 37481) (c := 37831)
    (xs := segment14_11) (ys := primes14_12) (by decide) (by decide)
    segment14_11_eq primes14_12_eq

private def primes14_10 : List ℕ := segment14_10 ++ primes14_11

private theorem primes14_10_eq : primesIn 37081 37831 = primes14_10 := by
  unfold primes14_10
  exact primesIn_join_checked (a := 37081) (b := 37281) (c := 37831)
    (xs := segment14_10) (ys := primes14_11) (by decide) (by decide)
    segment14_10_eq primes14_11_eq

private def primes14_9 : List ℕ := segment14_9 ++ primes14_10

private theorem primes14_9_eq : primesIn 36881 37831 = primes14_9 := by
  unfold primes14_9
  exact primesIn_join_checked (a := 36881) (b := 37081) (c := 37831)
    (xs := segment14_9) (ys := primes14_10) (by decide) (by decide)
    segment14_9_eq primes14_10_eq

private def primes14_8 : List ℕ := segment14_8 ++ primes14_9

private theorem primes14_8_eq : primesIn 36681 37831 = primes14_8 := by
  unfold primes14_8
  exact primesIn_join_checked (a := 36681) (b := 36881) (c := 37831)
    (xs := segment14_8) (ys := primes14_9) (by decide) (by decide)
    segment14_8_eq primes14_9_eq

private def primes14_7 : List ℕ := segment14_7 ++ primes14_8

private theorem primes14_7_eq : primesIn 36481 37831 = primes14_7 := by
  unfold primes14_7
  exact primesIn_join_checked (a := 36481) (b := 36681) (c := 37831)
    (xs := segment14_7) (ys := primes14_8) (by decide) (by decide)
    segment14_7_eq primes14_8_eq

private def primes14_6 : List ℕ := segment14_6 ++ primes14_7

private theorem primes14_6_eq : primesIn 36281 37831 = primes14_6 := by
  unfold primes14_6
  exact primesIn_join_checked (a := 36281) (b := 36481) (c := 37831)
    (xs := segment14_6) (ys := primes14_7) (by decide) (by decide)
    segment14_6_eq primes14_7_eq

private def primes14_5 : List ℕ := segment14_5 ++ primes14_6

private theorem primes14_5_eq : primesIn 36081 37831 = primes14_5 := by
  unfold primes14_5
  exact primesIn_join_checked (a := 36081) (b := 36281) (c := 37831)
    (xs := segment14_5) (ys := primes14_6) (by decide) (by decide)
    segment14_5_eq primes14_6_eq

private def primes14_4 : List ℕ := segment14_4 ++ primes14_5

private theorem primes14_4_eq : primesIn 35881 37831 = primes14_4 := by
  unfold primes14_4
  exact primesIn_join_checked (a := 35881) (b := 36081) (c := 37831)
    (xs := segment14_4) (ys := primes14_5) (by decide) (by decide)
    segment14_4_eq primes14_5_eq

private def primes14_3 : List ℕ := segment14_3 ++ primes14_4

private theorem primes14_3_eq : primesIn 35681 37831 = primes14_3 := by
  unfold primes14_3
  exact primesIn_join_checked (a := 35681) (b := 35881) (c := 37831)
    (xs := segment14_3) (ys := primes14_4) (by decide) (by decide)
    segment14_3_eq primes14_4_eq

private def primes14_2 : List ℕ := segment14_2 ++ primes14_3

private theorem primes14_2_eq : primesIn 35481 37831 = primes14_2 := by
  unfold primes14_2
  exact primesIn_join_checked (a := 35481) (b := 35681) (c := 37831)
    (xs := segment14_2) (ys := primes14_3) (by decide) (by decide)
    segment14_2_eq primes14_3_eq

private def primes14_1 : List ℕ := segment14_1 ++ primes14_2

private theorem primes14_1_eq : primesIn 35281 37831 = primes14_1 := by
  unfold primes14_1
  exact primesIn_join_checked (a := 35281) (b := 35481) (c := 37831)
    (xs := segment14_1) (ys := primes14_2) (by decide) (by decide)
    segment14_1_eq primes14_2_eq

private def primes14_0 : List ℕ := segment14_0 ++ primes14_1

private theorem primes14_0_eq : primesIn 35081 37831 = primes14_0 := by
  unfold primes14_0
  exact primesIn_join_checked (a := 35081) (b := 35281) (c := 37831)
    (xs := segment14_0) (ys := primes14_1) (by decide) (by decide)
    segment14_0_eq primes14_1_eq

private def lengths14 : List ℕ := [7, 1, 4, 1, 1, 2, 3, 3, 4, 1, 2, 1, 3, 2, 3, 1, 1, 2, 6, 2, 4, 1, 2, 2, 3, 1, 4, 3, 1, 3, 2, 1, 2, 1, 10, 1, 4, 3, 2, 2, 2, 2, 1, 2, 3, 5, 3, 3, 1, 6, 2, 3, 5, 2, 2, 4, 5, 3, 2, 2, 5, 1, 1, 1, 2, 3, 2, 5, 2, 2, 5, 4, 2, 2, 1, 1, 5, 2, 2, 2, 4, 2, 5, 1, 1, 1, 2, 1, 7, 4, 7, 1, 1, 5, 3, 1, 1, 2, 1, 2]

theorem clusterBlock14 :
    VerifiedClusterBlock ⟨1200, 35081, some 35069⟩ ⟨1300, 37831, some 37813⟩ := by
  refine ⟨primes14_0, lengths14, primes14_0_eq, ?_, by decide +kernel⟩
  exact (encodedLengths_eq 1200 100 (by decide) (by decide +kernel)).trans (by decide +kernel)
