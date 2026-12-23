import Blocks

private def segment25_0 : List ℕ := [66083, 66089, 66103, 66107, 66109, 66137, 66161, 66169, 66173, 66179, 66191, 66221, 66239, 66271]

private theorem segment25_0_eq : primesIn 66083 66283 = segment25_0 := by decide +kernel

private def segment25_1 : List ℕ := [66293, 66301, 66337, 66343, 66347, 66359, 66361, 66373, 66377, 66383, 66403, 66413, 66431, 66449, 66457, 66463, 66467]

private theorem segment25_1_eq : primesIn 66283 66483 = segment25_1 := by decide +kernel

private def segment25_2 : List ℕ := [66491, 66499, 66509, 66523, 66529, 66533, 66541, 66553, 66569, 66571, 66587, 66593, 66601, 66617, 66629, 66643, 66653]

private theorem segment25_2_eq : primesIn 66483 66683 = segment25_2 := by decide +kernel

private def segment25_3 : List ℕ := [66683, 66697, 66701, 66713, 66721, 66733, 66739, 66749, 66751, 66763, 66791, 66797, 66809, 66821, 66841, 66851, 66853, 66863, 66877]

private theorem segment25_3_eq : primesIn 66683 66883 = segment25_3 := by decide +kernel

private def segment25_4 : List ℕ := [66883, 66889, 66919, 66923, 66931, 66943, 66947, 66949, 66959, 66973, 66977, 67003, 67021, 67033, 67043, 67049, 67057, 67061, 67073, 67079]

private theorem segment25_4_eq : primesIn 66883 67083 = segment25_4 := by decide +kernel

private def segment25_5 : List ℕ := [67103, 67121, 67129, 67139, 67141, 67153, 67157, 67169, 67181, 67187, 67189, 67211, 67213, 67217, 67219, 67231, 67247, 67261, 67271, 67273]

private theorem segment25_5_eq : primesIn 67083 67283 = segment25_5 := by decide +kernel

private def segment25_6 : List ℕ := [67289, 67307, 67339, 67343, 67349, 67369, 67391, 67399, 67409, 67411, 67421, 67427, 67429, 67433, 67447, 67453, 67477, 67481]

private theorem segment25_6_eq : primesIn 67283 67483 = segment25_6 := by decide +kernel

private def segment25_7 : List ℕ := [67489, 67493, 67499, 67511, 67523, 67531, 67537, 67547, 67559, 67567, 67577, 67579, 67589, 67601, 67607, 67619, 67631, 67651, 67679]

private theorem segment25_7_eq : primesIn 67483 67683 = segment25_7 := by decide +kernel

private def segment25_8 : List ℕ := [67699, 67709, 67723, 67733, 67741, 67751, 67757, 67759, 67763, 67777, 67783, 67789, 67801, 67807, 67819, 67829, 67843, 67853, 67867]

private theorem segment25_8_eq : primesIn 67683 67883 = segment25_8 := by decide +kernel

private def segment25_9 : List ℕ := [67883, 67891, 67901, 67927, 67931, 67933, 67939, 67943, 67957, 67961, 67967, 67979, 67987, 67993, 68023, 68041, 68053, 68059, 68071]

private theorem segment25_9_eq : primesIn 67883 68083 = segment25_9 := by decide +kernel

private def segment25_10 : List ℕ := [68087, 68099, 68111, 68113, 68141, 68147, 68161, 68171, 68207, 68209, 68213, 68219, 68227, 68239, 68261, 68279, 68281]

private theorem segment25_10_eq : primesIn 68083 68283 = segment25_10 := by decide +kernel

private def segment25_11 : List ℕ := [68311, 68329, 68351, 68371, 68389, 68399, 68437, 68443, 68447, 68449, 68473, 68477]

private theorem segment25_11_eq : primesIn 68283 68483 = segment25_11 := by decide +kernel

private def segment25_12 : List ℕ := [68483, 68489, 68491, 68501, 68507, 68521, 68531, 68539, 68543, 68567, 68581, 68597, 68611]

private theorem segment25_12_eq : primesIn 68483 68633 = segment25_12 := by decide +kernel

private def primes25_12 : List ℕ := segment25_12

private theorem primes25_12_eq : primesIn 68483 68633 = primes25_12 :=
  segment25_12_eq

private def primes25_11 : List ℕ := segment25_11 ++ primes25_12

private theorem primes25_11_eq : primesIn 68283 68633 = primes25_11 := by
  unfold primes25_11
  exact primesIn_join_checked (a := 68283) (b := 68483) (c := 68633)
    (xs := segment25_11) (ys := primes25_12) (by decide) (by decide)
    segment25_11_eq primes25_12_eq

private def primes25_10 : List ℕ := segment25_10 ++ primes25_11

private theorem primes25_10_eq : primesIn 68083 68633 = primes25_10 := by
  unfold primes25_10
  exact primesIn_join_checked (a := 68083) (b := 68283) (c := 68633)
    (xs := segment25_10) (ys := primes25_11) (by decide) (by decide)
    segment25_10_eq primes25_11_eq

private def primes25_9 : List ℕ := segment25_9 ++ primes25_10

private theorem primes25_9_eq : primesIn 67883 68633 = primes25_9 := by
  unfold primes25_9
  exact primesIn_join_checked (a := 67883) (b := 68083) (c := 68633)
    (xs := segment25_9) (ys := primes25_10) (by decide) (by decide)
    segment25_9_eq primes25_10_eq

private def primes25_8 : List ℕ := segment25_8 ++ primes25_9

private theorem primes25_8_eq : primesIn 67683 68633 = primes25_8 := by
  unfold primes25_8
  exact primesIn_join_checked (a := 67683) (b := 67883) (c := 68633)
    (xs := segment25_8) (ys := primes25_9) (by decide) (by decide)
    segment25_8_eq primes25_9_eq

private def primes25_7 : List ℕ := segment25_7 ++ primes25_8

private theorem primes25_7_eq : primesIn 67483 68633 = primes25_7 := by
  unfold primes25_7
  exact primesIn_join_checked (a := 67483) (b := 67683) (c := 68633)
    (xs := segment25_7) (ys := primes25_8) (by decide) (by decide)
    segment25_7_eq primes25_8_eq

private def primes25_6 : List ℕ := segment25_6 ++ primes25_7

private theorem primes25_6_eq : primesIn 67283 68633 = primes25_6 := by
  unfold primes25_6
  exact primesIn_join_checked (a := 67283) (b := 67483) (c := 68633)
    (xs := segment25_6) (ys := primes25_7) (by decide) (by decide)
    segment25_6_eq primes25_7_eq

private def primes25_5 : List ℕ := segment25_5 ++ primes25_6

private theorem primes25_5_eq : primesIn 67083 68633 = primes25_5 := by
  unfold primes25_5
  exact primesIn_join_checked (a := 67083) (b := 67283) (c := 68633)
    (xs := segment25_5) (ys := primes25_6) (by decide) (by decide)
    segment25_5_eq primes25_6_eq

private def primes25_4 : List ℕ := segment25_4 ++ primes25_5

private theorem primes25_4_eq : primesIn 66883 68633 = primes25_4 := by
  unfold primes25_4
  exact primesIn_join_checked (a := 66883) (b := 67083) (c := 68633)
    (xs := segment25_4) (ys := primes25_5) (by decide) (by decide)
    segment25_4_eq primes25_5_eq

private def primes25_3 : List ℕ := segment25_3 ++ primes25_4

private theorem primes25_3_eq : primesIn 66683 68633 = primes25_3 := by
  unfold primes25_3
  exact primesIn_join_checked (a := 66683) (b := 66883) (c := 68633)
    (xs := segment25_3) (ys := primes25_4) (by decide) (by decide)
    segment25_3_eq primes25_4_eq

private def primes25_2 : List ℕ := segment25_2 ++ primes25_3

private theorem primes25_2_eq : primesIn 66483 68633 = primes25_2 := by
  unfold primes25_2
  exact primesIn_join_checked (a := 66483) (b := 66683) (c := 68633)
    (xs := segment25_2) (ys := primes25_3) (by decide) (by decide)
    segment25_2_eq primes25_3_eq

private def primes25_1 : List ℕ := segment25_1 ++ primes25_2

private theorem primes25_1_eq : primesIn 66283 68633 = primes25_1 := by
  unfold primes25_1
  exact primesIn_join_checked (a := 66283) (b := 66483) (c := 68633)
    (xs := segment25_1) (ys := primes25_2) (by decide) (by decide)
    segment25_1_eq primes25_2_eq

private def primes25_0 : List ℕ := segment25_0 ++ primes25_1

private theorem primes25_0_eq : primesIn 66083 68633 = primes25_0 := by
  unfold primes25_0
  exact primesIn_join_checked (a := 66083) (b := 66283) (c := 68633)
    (xs := segment25_0) (ys := primes25_1) (by decide) (by decide)
    segment25_0_eq primes25_1_eq

private def lengths25 : List ℕ := [2, 3, 1, 4, 1, 1, 1, 1, 2, 3, 2, 3, 2, 1, 4, 3, 4, 1, 2, 3, 1, 1, 2, 1, 2, 2, 4, 1, 2, 1, 1, 4, 3, 3, 4, 2, 1, 1, 5, 2, 1, 4, 2, 1, 3, 4, 1, 1, 3, 1, 1, 3, 1, 8, 2, 5, 1, 4, 5, 2, 1, 1, 1, 1, 2, 7, 3, 2, 2, 2, 1, 3, 5, 3, 3, 1, 1, 2, 1, 1, 1, 2, 2, 2, 5, 1, 1, 2, 1, 1, 1, 1, 2, 4, 7, 4, 1, 1, 1, 1]

theorem clusterBlock25 :
    VerifiedClusterBlock ⟨2300, 66083, some 66071⟩ ⟨2400, 68633, some 68611⟩ := by
  refine ⟨primes25_0, lengths25, primes25_0_eq, ?_, by decide +kernel⟩
  exact (encodedLengths_eq 2300 100 (by decide) (by decide +kernel)).trans (by decide +kernel)

private def segment26_0 : List ℕ := [68633, 68639, 68659, 68669, 68683, 68687, 68699, 68711, 68713, 68729, 68737, 68743, 68749, 68767, 68771, 68777, 68791, 68813, 68819, 68821]

private theorem segment26_0_eq : primesIn 68633 68833 = segment26_0 := by decide +kernel

private def segment26_1 : List ℕ := [68863, 68879, 68881, 68891, 68897, 68899, 68903, 68909, 68917, 68927, 68947, 68963, 68993, 69001, 69011, 69019, 69029, 69031]

private theorem segment26_1_eq : primesIn 68833 69033 = segment26_1 := by decide +kernel

private def segment26_2 : List ℕ := [69061, 69067, 69073, 69109, 69119, 69127, 69143, 69149, 69151, 69163, 69191, 69193, 69197, 69203, 69221]

private theorem segment26_2_eq : primesIn 69033 69233 = segment26_2 := by decide +kernel

private def segment26_3 : List ℕ := [69233, 69239, 69247, 69257, 69259, 69263, 69313, 69317, 69337, 69341, 69371, 69379, 69383, 69389, 69401, 69403, 69427, 69431]

private theorem segment26_3_eq : primesIn 69233 69433 = segment26_3 := by decide +kernel

private def segment26_4 : List ℕ := [69439, 69457, 69463, 69467, 69473, 69481, 69491, 69493, 69497, 69499, 69539, 69557, 69593, 69623]

private theorem segment26_4_eq : primesIn 69433 69633 = segment26_4 := by decide +kernel

private def segment26_5 : List ℕ := [69653, 69661, 69677, 69691, 69697, 69709, 69737, 69739, 69761, 69763, 69767, 69779, 69809, 69821, 69827, 69829]

private theorem segment26_5_eq : primesIn 69633 69833 = segment26_5 := by decide +kernel

private def segment26_6 : List ℕ := [69833, 69847, 69857, 69859, 69877, 69899, 69911, 69929, 69931, 69941, 69959, 69991, 69997, 70001, 70003, 70009, 70019]

private theorem segment26_6_eq : primesIn 69833 70033 = segment26_6 := by decide +kernel

private def segment26_7 : List ℕ := [70039, 70051, 70061, 70067, 70079, 70099, 70111, 70117, 70121, 70123, 70139, 70141, 70157, 70163, 70177, 70181, 70183, 70199, 70201, 70207, 70223, 70229]

private theorem segment26_7_eq : primesIn 70033 70233 = segment26_7 := by decide +kernel

private def segment26_8 : List ℕ := [70237, 70241, 70249, 70271, 70289, 70297, 70309, 70313, 70321, 70327, 70351, 70373, 70379, 70381, 70393, 70423, 70429]

private theorem segment26_8_eq : primesIn 70233 70433 = segment26_8 := by decide +kernel

private def segment26_9 : List ℕ := [70439, 70451, 70457, 70459, 70481, 70487, 70489, 70501, 70507, 70529, 70537, 70549, 70571, 70573, 70583, 70589, 70607, 70619, 70621, 70627]

private theorem segment26_9_eq : primesIn 70433 70633 = segment26_9 := by decide +kernel

private def segment26_10 : List ℕ := [70639, 70657, 70663, 70667, 70687, 70709, 70717, 70729, 70753, 70769, 70783, 70793, 70823]

private theorem segment26_10_eq : primesIn 70633 70833 = segment26_10 := by decide +kernel

private def segment26_11 : List ℕ := [70841, 70843, 70849, 70853, 70867, 70877, 70879, 70891, 70901, 70913, 70919, 70921, 70937, 70949, 70951, 70957, 70969, 70979, 70981, 70991, 70997, 70999, 71011, 71023]

private theorem segment26_11_eq : primesIn 70833 71033 = segment26_11 := by decide +kernel

private def segment26_12 : List ℕ := [71039, 71059, 71069, 71081, 71089, 71119, 71129, 71143, 71147, 71153, 71161, 71167, 71171, 71191, 71209]

private theorem segment26_12_eq : primesIn 71033 71233 = segment26_12 := by decide +kernel

private def segment26_13 : List ℕ := [71233, 71237, 71249, 71257, 71261, 71263, 71287, 71293]

private theorem segment26_13_eq : primesIn 71233 71317 = segment26_13 := by decide +kernel

private def primes26_13 : List ℕ := segment26_13

private theorem primes26_13_eq : primesIn 71233 71317 = primes26_13 :=
  segment26_13_eq

private def primes26_12 : List ℕ := segment26_12 ++ primes26_13

private theorem primes26_12_eq : primesIn 71033 71317 = primes26_12 := by
  unfold primes26_12
  exact primesIn_join_checked (a := 71033) (b := 71233) (c := 71317)
    (xs := segment26_12) (ys := primes26_13) (by decide) (by decide)
    segment26_12_eq primes26_13_eq

private def primes26_11 : List ℕ := segment26_11 ++ primes26_12

private theorem primes26_11_eq : primesIn 70833 71317 = primes26_11 := by
  unfold primes26_11
  exact primesIn_join_checked (a := 70833) (b := 71033) (c := 71317)
    (xs := segment26_11) (ys := primes26_12) (by decide) (by decide)
    segment26_11_eq primes26_12_eq

private def primes26_10 : List ℕ := segment26_10 ++ primes26_11

private theorem primes26_10_eq : primesIn 70633 71317 = primes26_10 := by
  unfold primes26_10
  exact primesIn_join_checked (a := 70633) (b := 70833) (c := 71317)
    (xs := segment26_10) (ys := primes26_11) (by decide) (by decide)
    segment26_10_eq primes26_11_eq

private def primes26_9 : List ℕ := segment26_9 ++ primes26_10

private theorem primes26_9_eq : primesIn 70433 71317 = primes26_9 := by
  unfold primes26_9
  exact primesIn_join_checked (a := 70433) (b := 70633) (c := 71317)
    (xs := segment26_9) (ys := primes26_10) (by decide) (by decide)
    segment26_9_eq primes26_10_eq

private def primes26_8 : List ℕ := segment26_8 ++ primes26_9

private theorem primes26_8_eq : primesIn 70233 71317 = primes26_8 := by
  unfold primes26_8
  exact primesIn_join_checked (a := 70233) (b := 70433) (c := 71317)
    (xs := segment26_8) (ys := primes26_9) (by decide) (by decide)
    segment26_8_eq primes26_9_eq

private def primes26_7 : List ℕ := segment26_7 ++ primes26_8

private theorem primes26_7_eq : primesIn 70033 71317 = primes26_7 := by
  unfold primes26_7
  exact primesIn_join_checked (a := 70033) (b := 70233) (c := 71317)
    (xs := segment26_7) (ys := primes26_8) (by decide) (by decide)
    segment26_7_eq primes26_8_eq

private def primes26_6 : List ℕ := segment26_6 ++ primes26_7

private theorem primes26_6_eq : primesIn 69833 71317 = primes26_6 := by
  unfold primes26_6
  exact primesIn_join_checked (a := 69833) (b := 70033) (c := 71317)
    (xs := segment26_6) (ys := primes26_7) (by decide) (by decide)
    segment26_6_eq primes26_7_eq

private def primes26_5 : List ℕ := segment26_5 ++ primes26_6

private theorem primes26_5_eq : primesIn 69633 71317 = primes26_5 := by
  unfold primes26_5
  exact primesIn_join_checked (a := 69633) (b := 69833) (c := 71317)
    (xs := segment26_5) (ys := primes26_6) (by decide) (by decide)
    segment26_5_eq primes26_6_eq

private def primes26_4 : List ℕ := segment26_4 ++ primes26_5

private theorem primes26_4_eq : primesIn 69433 71317 = primes26_4 := by
  unfold primes26_4
  exact primesIn_join_checked (a := 69433) (b := 69633) (c := 71317)
    (xs := segment26_4) (ys := primes26_5) (by decide) (by decide)
    segment26_4_eq primes26_5_eq

private def primes26_3 : List ℕ := segment26_3 ++ primes26_4

private theorem primes26_3_eq : primesIn 69233 71317 = primes26_3 := by
  unfold primes26_3
  exact primesIn_join_checked (a := 69233) (b := 69433) (c := 71317)
    (xs := segment26_3) (ys := primes26_4) (by decide) (by decide)
    segment26_3_eq primes26_4_eq

private def primes26_2 : List ℕ := segment26_2 ++ primes26_3

private theorem primes26_2_eq : primesIn 69033 71317 = primes26_2 := by
  unfold primes26_2
  exact primesIn_join_checked (a := 69033) (b := 69233) (c := 71317)
    (xs := segment26_2) (ys := primes26_3) (by decide) (by decide)
    segment26_2_eq primes26_3_eq

private def primes26_1 : List ℕ := segment26_1 ++ primes26_2

private theorem primes26_1_eq : primesIn 68833 71317 = primes26_1 := by
  unfold primes26_1
  exact primesIn_join_checked (a := 68833) (b := 69033) (c := 71317)
    (xs := segment26_1) (ys := primes26_2) (by decide) (by decide)
    segment26_1_eq primes26_2_eq

private def primes26_0 : List ℕ := segment26_0 ++ primes26_1

private theorem primes26_0_eq : primesIn 68633 71317 = primes26_0 := by
  unfold primes26_0
  exact primesIn_join_checked (a := 68633) (b := 68833) (c := 71317)
    (xs := segment26_0) (ys := primes26_1) (by decide) (by decide)
    segment26_0_eq primes26_1_eq

private def lengths26 : List ℕ := [2, 2, 2, 1, 2, 4, 3, 1, 3, 1, 9, 1, 1, 6, 3, 3, 3, 1, 4, 1, 6, 2, 2, 4, 2, 3, 9, 1, 1, 1, 1, 2, 1, 2, 1, 2, 3, 1, 1, 4, 3, 1, 1, 1, 3, 1, 6, 1, 3, 1, 1, 4, 2, 2, 3, 3, 5, 1, 2, 4, 1, 3, 1, 3, 3, 3, 2, 2, 1, 4, 1, 3, 1, 3, 1, 2, 1, 1, 1, 2, 1, 4, 3, 2, 3, 1, 3, 6, 1, 1, 1, 2, 2, 2, 6, 1, 1, 2, 4, 2]

theorem clusterBlock26 :
    VerifiedClusterBlock ⟨2400, 68633, some 68611⟩ ⟨2500, 71317, some 71293⟩ := by
  refine ⟨primes26_0, lengths26, primes26_0_eq, ?_, by decide +kernel⟩
  exact (encodedLengths_eq 2400 100 (by decide) (by decide +kernel)).trans (by decide +kernel)

private def segment27_0 : List ℕ := [71317, 71327, 71329, 71333, 71339, 71341, 71347, 71353, 71359, 71363, 71387, 71389, 71399, 71411, 71413, 71419, 71429, 71437, 71443, 71453, 71471, 71473, 71479, 71483, 71503]

private theorem segment27_0_eq : primesIn 71317 71517 = segment27_0 := by decide +kernel

private def segment27_1 : List ℕ := [71527, 71537, 71549, 71551, 71563, 71569, 71593, 71597, 71633, 71647, 71663, 71671, 71693, 71699, 71707, 71711, 71713]

private theorem segment27_1_eq : primesIn 71517 71717 = segment27_1 := by decide +kernel

private def segment27_2 : List ℕ := [71719, 71741, 71761, 71777, 71789, 71807, 71809, 71821, 71837, 71843, 71849, 71861, 71867, 71879, 71881, 71887, 71899, 71909]

private theorem segment27_2_eq : primesIn 71717 71917 = segment27_2 := by decide +kernel

private def segment27_3 : List ℕ := [71917, 71933, 71941, 71947, 71963, 71971, 71983, 71987, 71993, 71999, 72019, 72031, 72043, 72047, 72053, 72073, 72077, 72089, 72091, 72101, 72103, 72109]

private theorem segment27_3_eq : primesIn 71917 72117 = segment27_3 := by decide +kernel

private def segment27_4 : List ℕ := [72139, 72161, 72167, 72169, 72173, 72211, 72221, 72223, 72227, 72229, 72251, 72253, 72269, 72271, 72277, 72287, 72307, 72313]

private theorem segment27_4_eq : primesIn 72117 72317 = segment27_4 := by decide +kernel

private def segment27_5 : List ℕ := [72337, 72341, 72353, 72367, 72379, 72383, 72421, 72431, 72461, 72467, 72469, 72481, 72493, 72497, 72503]

private theorem segment27_5_eq : primesIn 72317 72517 = segment27_5 := by decide +kernel

private def segment27_6 : List ℕ := [72533, 72547, 72551, 72559, 72577, 72613, 72617, 72623, 72643, 72647, 72649, 72661, 72671, 72673, 72679, 72689, 72701, 72707]

private theorem segment27_6_eq : primesIn 72517 72717 = segment27_6 := by decide +kernel

private def segment27_7 : List ℕ := [72719, 72727, 72733, 72739, 72763, 72767, 72797, 72817, 72823, 72859, 72869, 72871, 72883, 72889, 72893, 72901, 72907, 72911]

private theorem segment27_7_eq : primesIn 72717 72917 = segment27_7 := by decide +kernel

private def segment27_8 : List ℕ := [72923, 72931, 72937, 72949, 72953, 72959, 72973, 72977, 72997, 73009, 73013, 73019, 73037, 73039, 73043, 73061, 73063, 73079, 73091]

private theorem segment27_8_eq : primesIn 72917 73117 = segment27_8 := by decide +kernel

private def segment27_9 : List ℕ := [73121, 73127, 73133, 73141, 73181, 73189, 73237, 73243, 73259, 73277, 73291, 73303, 73309]

private theorem segment27_9_eq : primesIn 73117 73317 = segment27_9 := by decide +kernel

private def segment27_10 : List ℕ := [73327, 73331, 73351, 73361, 73363, 73369, 73379, 73387, 73417, 73421, 73433, 73453, 73459, 73471, 73477, 73483]

private theorem segment27_10_eq : primesIn 73317 73517 = segment27_10 := by decide +kernel

private def segment27_11 : List ℕ := [73517, 73523, 73529, 73547, 73553, 73561, 73571, 73583, 73589, 73597, 73607, 73609, 73613, 73637, 73643, 73651, 73673, 73679, 73681, 73693, 73699, 73709]

private theorem segment27_11_eq : primesIn 73517 73717 = segment27_11 := by decide +kernel

private def segment27_12 : List ℕ := [73721, 73727, 73751, 73757, 73771, 73783, 73819, 73823, 73847, 73849, 73859, 73867, 73877, 73883, 73897, 73907]

private theorem segment27_12_eq : primesIn 73717 73917 = segment27_12 := by decide +kernel

private def segment27_13 : List ℕ := [73939, 73943, 73951, 73961, 73973, 73999, 74017, 74021, 74027, 74047, 74051, 74071, 74077, 74093, 74099, 74101]

private theorem segment27_13_eq : primesIn 73917 74117 = segment27_13 := by decide +kernel

private def segment27_14 : List ℕ := []

private theorem segment27_14_eq : primesIn 74117 74131 = segment27_14 := by decide +kernel

private def primes27_14 : List ℕ := segment27_14

private theorem primes27_14_eq : primesIn 74117 74131 = primes27_14 :=
  segment27_14_eq

private def primes27_13 : List ℕ := segment27_13 ++ primes27_14

private theorem primes27_13_eq : primesIn 73917 74131 = primes27_13 := by
  unfold primes27_13
  exact primesIn_join_checked (a := 73917) (b := 74117) (c := 74131)
    (xs := segment27_13) (ys := primes27_14) (by decide) (by decide)
    segment27_13_eq primes27_14_eq

private def primes27_12 : List ℕ := segment27_12 ++ primes27_13

private theorem primes27_12_eq : primesIn 73717 74131 = primes27_12 := by
  unfold primes27_12
  exact primesIn_join_checked (a := 73717) (b := 73917) (c := 74131)
    (xs := segment27_12) (ys := primes27_13) (by decide) (by decide)
    segment27_12_eq primes27_13_eq

private def primes27_11 : List ℕ := segment27_11 ++ primes27_12

private theorem primes27_11_eq : primesIn 73517 74131 = primes27_11 := by
  unfold primes27_11
  exact primesIn_join_checked (a := 73517) (b := 73717) (c := 74131)
    (xs := segment27_11) (ys := primes27_12) (by decide) (by decide)
    segment27_11_eq primes27_12_eq

private def primes27_10 : List ℕ := segment27_10 ++ primes27_11

private theorem primes27_10_eq : primesIn 73317 74131 = primes27_10 := by
  unfold primes27_10
  exact primesIn_join_checked (a := 73317) (b := 73517) (c := 74131)
    (xs := segment27_10) (ys := primes27_11) (by decide) (by decide)
    segment27_10_eq primes27_11_eq

private def primes27_9 : List ℕ := segment27_9 ++ primes27_10

private theorem primes27_9_eq : primesIn 73117 74131 = primes27_9 := by
  unfold primes27_9
  exact primesIn_join_checked (a := 73117) (b := 73317) (c := 74131)
    (xs := segment27_9) (ys := primes27_10) (by decide) (by decide)
    segment27_9_eq primes27_10_eq

private def primes27_8 : List ℕ := segment27_8 ++ primes27_9

private theorem primes27_8_eq : primesIn 72917 74131 = primes27_8 := by
  unfold primes27_8
  exact primesIn_join_checked (a := 72917) (b := 73117) (c := 74131)
    (xs := segment27_8) (ys := primes27_9) (by decide) (by decide)
    segment27_8_eq primes27_9_eq

private def primes27_7 : List ℕ := segment27_7 ++ primes27_8

private theorem primes27_7_eq : primesIn 72717 74131 = primes27_7 := by
  unfold primes27_7
  exact primesIn_join_checked (a := 72717) (b := 72917) (c := 74131)
    (xs := segment27_7) (ys := primes27_8) (by decide) (by decide)
    segment27_7_eq primes27_8_eq

private def primes27_6 : List ℕ := segment27_6 ++ primes27_7

private theorem primes27_6_eq : primesIn 72517 74131 = primes27_6 := by
  unfold primes27_6
  exact primesIn_join_checked (a := 72517) (b := 72717) (c := 74131)
    (xs := segment27_6) (ys := primes27_7) (by decide) (by decide)
    segment27_6_eq primes27_7_eq

private def primes27_5 : List ℕ := segment27_5 ++ primes27_6

private theorem primes27_5_eq : primesIn 72317 74131 = primes27_5 := by
  unfold primes27_5
  exact primesIn_join_checked (a := 72317) (b := 72517) (c := 74131)
    (xs := segment27_5) (ys := primes27_6) (by decide) (by decide)
    segment27_5_eq primes27_6_eq

private def primes27_4 : List ℕ := segment27_4 ++ primes27_5

private theorem primes27_4_eq : primesIn 72117 74131 = primes27_4 := by
  unfold primes27_4
  exact primesIn_join_checked (a := 72117) (b := 72317) (c := 74131)
    (xs := segment27_4) (ys := primes27_5) (by decide) (by decide)
    segment27_4_eq primes27_5_eq

private def primes27_3 : List ℕ := segment27_3 ++ primes27_4

private theorem primes27_3_eq : primesIn 71917 74131 = primes27_3 := by
  unfold primes27_3
  exact primesIn_join_checked (a := 71917) (b := 72117) (c := 74131)
    (xs := segment27_3) (ys := primes27_4) (by decide) (by decide)
    segment27_3_eq primes27_4_eq

private def primes27_2 : List ℕ := segment27_2 ++ primes27_3

private theorem primes27_2_eq : primesIn 71717 74131 = primes27_2 := by
  unfold primes27_2
  exact primesIn_join_checked (a := 71717) (b := 71917) (c := 74131)
    (xs := segment27_2) (ys := primes27_3) (by decide) (by decide)
    segment27_2_eq primes27_3_eq

private def primes27_1 : List ℕ := segment27_1 ++ primes27_2

private theorem primes27_1_eq : primesIn 71517 74131 = primes27_1 := by
  unfold primes27_1
  exact primesIn_join_checked (a := 71517) (b := 71717) (c := 74131)
    (xs := segment27_1) (ys := primes27_2) (by decide) (by decide)
    segment27_1_eq primes27_2_eq

private def primes27_0 : List ℕ := segment27_0 ++ primes27_1

private theorem primes27_0_eq : primesIn 71317 74131 = primes27_0 := by
  unfold primes27_0
  exact primesIn_join_checked (a := 71317) (b := 71517) (c := 74131)
    (xs := segment27_0) (ys := primes27_1) (by decide) (by decide)
    segment27_0_eq primes27_1_eq

private def lengths27 : List ℕ := [10, 3, 7, 4, 1, 2, 2, 2, 2, 1, 1, 2, 6, 1, 1, 1, 1, 2, 1, 3, 2, 3, 3, 3, 2, 4, 1, 1, 3, 2, 5, 1, 4, 5, 2, 4, 2, 2, 1, 1, 2, 2, 3, 1, 3, 1, 3, 1, 3, 3, 5, 2, 4, 2, 1, 2, 3, 6, 3, 3, 2, 1, 3, 3, 2, 1, 1, 4, 2, 2, 1, 1, 1, 2, 2, 6, 2, 1, 2, 3, 3, 4, 6, 3, 3, 3, 2, 2, 1, 1, 2, 6, 2, 4, 1, 1, 3, 2, 2, 3]

theorem clusterBlock27 :
    VerifiedClusterBlock ⟨2500, 71317, some 71293⟩ ⟨2600, 74131, some 74101⟩ := by
  refine ⟨primes27_0, lengths27, primes27_0_eq, ?_, by decide +kernel⟩
  exact (encodedLengths_eq 2500 100 (by decide) (by decide +kernel)).trans (by decide +kernel)

private def segment28_0 : List ℕ := [74131, 74143, 74149, 74159, 74161, 74167, 74177, 74189, 74197, 74201, 74203, 74209, 74219, 74231, 74257, 74279, 74287, 74293, 74297, 74311, 74317, 74323]

private theorem segment28_0_eq : primesIn 74131 74331 = segment28_0 := by decide +kernel

private def segment28_1 : List ℕ := [74353, 74357, 74363, 74377, 74381, 74383, 74411, 74413, 74419, 74441, 74449, 74453, 74471, 74489, 74507, 74509, 74521, 74527]

private theorem segment28_1_eq : primesIn 74331 74531 = segment28_1 := by decide +kernel

private def segment28_2 : List ℕ := [74531, 74551, 74561, 74567, 74573, 74587, 74597, 74609, 74611, 74623, 74653, 74687, 74699, 74707, 74713, 74717, 74719, 74729]

private theorem segment28_2_eq : primesIn 74531 74731 = segment28_2 := by decide +kernel

private def segment28_3 : List ℕ := [74731, 74747, 74759, 74761, 74771, 74779, 74797, 74821, 74827, 74831, 74843, 74857, 74861, 74869, 74873, 74887, 74891, 74897, 74903, 74923, 74929]

private theorem segment28_3_eq : primesIn 74731 74931 = segment28_3 := by decide +kernel

private def segment28_4 : List ℕ := [74933, 74941, 74959, 75011, 75013, 75017, 75029, 75037, 75041, 75079, 75083, 75109]

private theorem segment28_4_eq : primesIn 74931 75131 = segment28_4 := by decide +kernel

private def segment28_5 : List ℕ := [75133, 75149, 75161, 75167, 75169, 75181, 75193, 75209, 75211, 75217, 75223, 75227, 75239, 75253, 75269, 75277, 75289, 75307, 75323, 75329]

private theorem segment28_5_eq : primesIn 75131 75331 = segment28_5 := by decide +kernel

private def segment28_6 : List ℕ := [75337, 75347, 75353, 75367, 75377, 75389, 75391, 75401, 75403, 75407, 75431, 75437, 75479, 75503, 75511, 75521, 75527]

private theorem segment28_6_eq : primesIn 75331 75531 = segment28_6 := by decide +kernel

private def segment28_7 : List ℕ := [75533, 75539, 75541, 75553, 75557, 75571, 75577, 75583, 75611, 75617, 75619, 75629, 75641, 75653, 75659, 75679, 75683, 75689, 75703, 75707, 75709, 75721]

private theorem segment28_7_eq : primesIn 75531 75731 = segment28_7 := by decide +kernel

private def segment28_8 : List ℕ := [75731, 75743, 75767, 75773, 75781, 75787, 75793, 75797, 75821, 75833, 75853, 75869, 75883, 75913]

private theorem segment28_8_eq : primesIn 75731 75931 = segment28_8 := by decide +kernel

private def segment28_9 : List ℕ := [75931, 75937, 75941, 75967, 75979, 75983, 75989, 75991, 75997, 76001, 76003, 76031, 76039, 76079, 76081, 76091, 76099, 76103, 76123, 76129]

private theorem segment28_9_eq : primesIn 75931 76131 = segment28_9 := by decide +kernel

private def segment28_10 : List ℕ := [76147, 76157, 76159, 76163, 76207, 76213, 76231, 76243, 76249, 76253, 76259, 76261, 76283, 76289, 76303]

private theorem segment28_10_eq : primesIn 76131 76331 = segment28_10 := by decide +kernel

private def segment28_11 : List ℕ := [76333, 76343, 76367, 76369, 76379, 76387, 76403, 76421, 76423, 76441, 76463, 76471, 76481, 76487, 76493, 76507, 76511, 76519]

private theorem segment28_11_eq : primesIn 76331 76531 = segment28_11 := by decide +kernel

private def segment28_12 : List ℕ := [76537, 76541, 76543, 76561, 76579, 76597, 76603, 76607, 76631, 76649, 76651, 76667, 76673, 76679, 76697, 76717]

private theorem segment28_12_eq : primesIn 76531 76731 = segment28_12 := by decide +kernel

private def segment28_13 : List ℕ := [76733, 76753, 76757, 76771, 76777, 76781, 76801]

private theorem segment28_13_eq : primesIn 76731 76819 = segment28_13 := by decide +kernel

private def primes28_13 : List ℕ := segment28_13

private theorem primes28_13_eq : primesIn 76731 76819 = primes28_13 :=
  segment28_13_eq

private def primes28_12 : List ℕ := segment28_12 ++ primes28_13

private theorem primes28_12_eq : primesIn 76531 76819 = primes28_12 := by
  unfold primes28_12
  exact primesIn_join_checked (a := 76531) (b := 76731) (c := 76819)
    (xs := segment28_12) (ys := primes28_13) (by decide) (by decide)
    segment28_12_eq primes28_13_eq

private def primes28_11 : List ℕ := segment28_11 ++ primes28_12

private theorem primes28_11_eq : primesIn 76331 76819 = primes28_11 := by
  unfold primes28_11
  exact primesIn_join_checked (a := 76331) (b := 76531) (c := 76819)
    (xs := segment28_11) (ys := primes28_12) (by decide) (by decide)
    segment28_11_eq primes28_12_eq

private def primes28_10 : List ℕ := segment28_10 ++ primes28_11

private theorem primes28_10_eq : primesIn 76131 76819 = primes28_10 := by
  unfold primes28_10
  exact primesIn_join_checked (a := 76131) (b := 76331) (c := 76819)
    (xs := segment28_10) (ys := primes28_11) (by decide) (by decide)
    segment28_10_eq primes28_11_eq

private def primes28_9 : List ℕ := segment28_9 ++ primes28_10

private theorem primes28_9_eq : primesIn 75931 76819 = primes28_9 := by
  unfold primes28_9
  exact primesIn_join_checked (a := 75931) (b := 76131) (c := 76819)
    (xs := segment28_9) (ys := primes28_10) (by decide) (by decide)
    segment28_9_eq primes28_10_eq

private def primes28_8 : List ℕ := segment28_8 ++ primes28_9

private theorem primes28_8_eq : primesIn 75731 76819 = primes28_8 := by
  unfold primes28_8
  exact primesIn_join_checked (a := 75731) (b := 75931) (c := 76819)
    (xs := segment28_8) (ys := primes28_9) (by decide) (by decide)
    segment28_8_eq primes28_9_eq

private def primes28_7 : List ℕ := segment28_7 ++ primes28_8

private theorem primes28_7_eq : primesIn 75531 76819 = primes28_7 := by
  unfold primes28_7
  exact primesIn_join_checked (a := 75531) (b := 75731) (c := 76819)
    (xs := segment28_7) (ys := primes28_8) (by decide) (by decide)
    segment28_7_eq primes28_8_eq

private def primes28_6 : List ℕ := segment28_6 ++ primes28_7

private theorem primes28_6_eq : primesIn 75331 76819 = primes28_6 := by
  unfold primes28_6
  exact primesIn_join_checked (a := 75331) (b := 75531) (c := 76819)
    (xs := segment28_6) (ys := primes28_7) (by decide) (by decide)
    segment28_6_eq primes28_7_eq

private def primes28_5 : List ℕ := segment28_5 ++ primes28_6

private theorem primes28_5_eq : primesIn 75131 76819 = primes28_5 := by
  unfold primes28_5
  exact primesIn_join_checked (a := 75131) (b := 75331) (c := 76819)
    (xs := segment28_5) (ys := primes28_6) (by decide) (by decide)
    segment28_5_eq primes28_6_eq

private def primes28_4 : List ℕ := segment28_4 ++ primes28_5

private theorem primes28_4_eq : primesIn 74931 76819 = primes28_4 := by
  unfold primes28_4
  exact primesIn_join_checked (a := 74931) (b := 75131) (c := 76819)
    (xs := segment28_4) (ys := primes28_5) (by decide) (by decide)
    segment28_4_eq primes28_5_eq

private def primes28_3 : List ℕ := segment28_3 ++ primes28_4

private theorem primes28_3_eq : primesIn 74731 76819 = primes28_3 := by
  unfold primes28_3
  exact primesIn_join_checked (a := 74731) (b := 74931) (c := 76819)
    (xs := segment28_3) (ys := primes28_4) (by decide) (by decide)
    segment28_3_eq primes28_4_eq

private def primes28_2 : List ℕ := segment28_2 ++ primes28_3

private theorem primes28_2_eq : primesIn 74531 76819 = primes28_2 := by
  unfold primes28_2
  exact primesIn_join_checked (a := 74531) (b := 74731) (c := 76819)
    (xs := segment28_2) (ys := primes28_3) (by decide) (by decide)
    segment28_2_eq primes28_3_eq

private def primes28_1 : List ℕ := segment28_1 ++ primes28_2

private theorem primes28_1_eq : primesIn 74331 76819 = primes28_1 := by
  unfold primes28_1
  exact primesIn_join_checked (a := 74331) (b := 74531) (c := 76819)
    (xs := segment28_1) (ys := primes28_2) (by decide) (by decide)
    segment28_1_eq primes28_2_eq

private def primes28_0 : List ℕ := segment28_0 ++ primes28_1

private theorem primes28_0_eq : primesIn 74131 76819 = primes28_0 := by
  unfold primes28_0
  exact primesIn_join_checked (a := 74131) (b := 74331) (c := 76819)
    (xs := segment28_0) (ys := primes28_1) (by decide) (by decide)
    segment28_0_eq primes28_1_eq

private def lengths28 : List ℕ := [1, 6, 6, 1, 1, 4, 3, 3, 3, 3, 3, 1, 1, 2, 3, 4, 2, 2, 1, 1, 1, 7, 1, 4, 1, 3, 1, 4, 4, 4, 1, 3, 3, 2, 1, 1, 1, 3, 1, 1, 5, 1, 1, 2, 1, 1, 5, 2, 5, 2, 1, 7, 2, 3, 4, 1, 2, 3, 3, 2, 1, 6, 1, 1, 1, 1, 1, 1, 3, 1, 7, 2, 5, 2, 4, 2, 1, 5, 2, 1, 2, 4, 1, 2, 1, 5, 3, 3, 1, 1, 3, 1, 2, 3, 1, 1, 1, 2, 3, 1]

theorem clusterBlock28 :
    VerifiedClusterBlock ⟨2600, 74131, some 74101⟩ ⟨2700, 76819, some 76801⟩ := by
  refine ⟨primes28_0, lengths28, primes28_0_eq, ?_, by decide +kernel⟩
  exact (encodedLengths_eq 2600 100 (by decide) (by decide +kernel)).trans (by decide +kernel)

private def segment29_0 : List ℕ := [76819, 76829, 76831, 76837, 76847, 76871, 76873, 76883, 76907, 76913, 76919, 76943, 76949, 76961, 76963, 76991, 77003, 77017]

private theorem segment29_0_eq : primesIn 76819 77019 = segment29_0 := by decide +kernel

private def segment29_1 : List ℕ := [77023, 77029, 77041, 77047, 77069, 77081, 77093, 77101, 77137, 77141, 77153, 77167, 77171, 77191, 77201, 77213]

private theorem segment29_1_eq : primesIn 77019 77219 = segment29_1 := by decide +kernel

private def segment29_2 : List ℕ := [77237, 77239, 77243, 77249, 77261, 77263, 77267, 77269, 77279, 77291, 77317, 77323, 77339, 77347, 77351, 77359, 77369, 77377, 77383, 77417]

private theorem segment29_2_eq : primesIn 77219 77419 = segment29_2 := by decide +kernel

private def segment29_3 : List ℕ := [77419, 77431, 77447, 77471, 77477, 77479, 77489, 77491, 77509, 77513, 77521, 77527, 77543, 77549, 77551, 77557, 77563, 77569, 77573, 77587, 77591, 77611, 77617]

private theorem segment29_3_eq : primesIn 77419 77619 = segment29_3 := by decide +kernel

private def segment29_4 : List ℕ := [77621, 77641, 77647, 77659, 77681, 77687, 77689, 77699, 77711, 77713, 77719, 77723, 77731, 77743, 77747, 77761, 77773, 77783, 77797, 77801, 77813]

private theorem segment29_4_eq : primesIn 77619 77819 = segment29_4 := by decide +kernel

private def segment29_5 : List ℕ := [77839, 77849, 77863, 77867, 77893, 77899, 77929, 77933, 77951, 77969, 77977, 77983, 77999, 78007, 78017]

private theorem segment29_5_eq : primesIn 77819 78019 = segment29_5 := by decide +kernel

private def segment29_6 : List ℕ := [78031, 78041, 78049, 78059, 78079, 78101, 78121, 78137, 78139, 78157, 78163, 78167, 78173, 78179, 78191, 78193, 78203]

private theorem segment29_6_eq : primesIn 78019 78219 = segment29_6 := by decide +kernel

private def segment29_7 : List ℕ := [78229, 78233, 78241, 78259, 78277, 78283, 78301, 78307, 78311, 78317, 78341, 78347, 78367, 78401]

private theorem segment29_7_eq : primesIn 78219 78419 = segment29_7 := by decide +kernel

private def segment29_8 : List ℕ := [78427, 78437, 78439, 78467, 78479, 78487, 78497, 78509, 78511, 78517, 78539, 78541, 78553, 78569, 78571, 78577, 78583, 78593, 78607]

private theorem segment29_8_eq : primesIn 78419 78619 = segment29_8 := by decide +kernel

private def segment29_9 : List ℕ := [78623, 78643, 78649, 78653, 78691, 78697, 78707, 78713, 78721, 78737, 78779, 78781, 78787, 78791, 78797, 78803, 78809]

private theorem segment29_9_eq : primesIn 78619 78819 = segment29_9 := by decide +kernel

private def segment29_10 : List ℕ := [78823, 78839, 78853, 78857, 78877, 78887, 78889, 78893, 78901, 78919, 78929, 78941, 78977, 78979, 78989]

private theorem segment29_10_eq : primesIn 78819 79019 = segment29_10 := by decide +kernel

private def segment29_11 : List ℕ := [79031, 79039, 79043, 79063, 79087, 79103, 79111, 79133, 79139, 79147, 79151, 79153, 79159, 79181, 79187, 79193, 79201]

private theorem segment29_11_eq : primesIn 79019 79219 = segment29_11 := by decide +kernel

private def segment29_12 : List ℕ := [79229, 79231, 79241, 79259, 79273, 79279, 79283, 79301, 79309, 79319, 79333, 79337, 79349, 79357, 79367, 79379, 79393, 79397, 79399, 79411]

private theorem segment29_12_eq : primesIn 79219 79419 = segment29_12 := by decide +kernel

private def segment29_13 : List ℕ := [79423, 79427, 79433, 79451, 79481, 79493, 79531, 79537]

private theorem segment29_13_eq : primesIn 79419 79549 = segment29_13 := by decide +kernel

private def primes29_13 : List ℕ := segment29_13

private theorem primes29_13_eq : primesIn 79419 79549 = primes29_13 :=
  segment29_13_eq

private def primes29_12 : List ℕ := segment29_12 ++ primes29_13

private theorem primes29_12_eq : primesIn 79219 79549 = primes29_12 := by
  unfold primes29_12
  exact primesIn_join_checked (a := 79219) (b := 79419) (c := 79549)
    (xs := segment29_12) (ys := primes29_13) (by decide) (by decide)
    segment29_12_eq primes29_13_eq

private def primes29_11 : List ℕ := segment29_11 ++ primes29_12

private theorem primes29_11_eq : primesIn 79019 79549 = primes29_11 := by
  unfold primes29_11
  exact primesIn_join_checked (a := 79019) (b := 79219) (c := 79549)
    (xs := segment29_11) (ys := primes29_12) (by decide) (by decide)
    segment29_11_eq primes29_12_eq

private def primes29_10 : List ℕ := segment29_10 ++ primes29_11

private theorem primes29_10_eq : primesIn 78819 79549 = primes29_10 := by
  unfold primes29_10
  exact primesIn_join_checked (a := 78819) (b := 79019) (c := 79549)
    (xs := segment29_10) (ys := primes29_11) (by decide) (by decide)
    segment29_10_eq primes29_11_eq

private def primes29_9 : List ℕ := segment29_9 ++ primes29_10

private theorem primes29_9_eq : primesIn 78619 79549 = primes29_9 := by
  unfold primes29_9
  exact primesIn_join_checked (a := 78619) (b := 78819) (c := 79549)
    (xs := segment29_9) (ys := primes29_10) (by decide) (by decide)
    segment29_9_eq primes29_10_eq

private def primes29_8 : List ℕ := segment29_8 ++ primes29_9

private theorem primes29_8_eq : primesIn 78419 79549 = primes29_8 := by
  unfold primes29_8
  exact primesIn_join_checked (a := 78419) (b := 78619) (c := 79549)
    (xs := segment29_8) (ys := primes29_9) (by decide) (by decide)
    segment29_8_eq primes29_9_eq

private def primes29_7 : List ℕ := segment29_7 ++ primes29_8

private theorem primes29_7_eq : primesIn 78219 79549 = primes29_7 := by
  unfold primes29_7
  exact primesIn_join_checked (a := 78219) (b := 78419) (c := 79549)
    (xs := segment29_7) (ys := primes29_8) (by decide) (by decide)
    segment29_7_eq primes29_8_eq

private def primes29_6 : List ℕ := segment29_6 ++ primes29_7

private theorem primes29_6_eq : primesIn 78019 79549 = primes29_6 := by
  unfold primes29_6
  exact primesIn_join_checked (a := 78019) (b := 78219) (c := 79549)
    (xs := segment29_6) (ys := primes29_7) (by decide) (by decide)
    segment29_6_eq primes29_7_eq

private def primes29_5 : List ℕ := segment29_5 ++ primes29_6

private theorem primes29_5_eq : primesIn 77819 79549 = primes29_5 := by
  unfold primes29_5
  exact primesIn_join_checked (a := 77819) (b := 78019) (c := 79549)
    (xs := segment29_5) (ys := primes29_6) (by decide) (by decide)
    segment29_5_eq primes29_6_eq

private def primes29_4 : List ℕ := segment29_4 ++ primes29_5

private theorem primes29_4_eq : primesIn 77619 79549 = primes29_4 := by
  unfold primes29_4
  exact primesIn_join_checked (a := 77619) (b := 77819) (c := 79549)
    (xs := segment29_4) (ys := primes29_5) (by decide) (by decide)
    segment29_4_eq primes29_5_eq

private def primes29_3 : List ℕ := segment29_3 ++ primes29_4

private theorem primes29_3_eq : primesIn 77419 79549 = primes29_3 := by
  unfold primes29_3
  exact primesIn_join_checked (a := 77419) (b := 77619) (c := 79549)
    (xs := segment29_3) (ys := primes29_4) (by decide) (by decide)
    segment29_3_eq primes29_4_eq

private def primes29_2 : List ℕ := segment29_2 ++ primes29_3

private theorem primes29_2_eq : primesIn 77219 79549 = primes29_2 := by
  unfold primes29_2
  exact primesIn_join_checked (a := 77219) (b := 77419) (c := 79549)
    (xs := segment29_2) (ys := primes29_3) (by decide) (by decide)
    segment29_2_eq primes29_3_eq

private def primes29_1 : List ℕ := segment29_1 ++ primes29_2

private theorem primes29_1_eq : primesIn 77019 79549 = primes29_1 := by
  unfold primes29_1
  exact primesIn_join_checked (a := 77019) (b := 77219) (c := 79549)
    (xs := segment29_1) (ys := primes29_2) (by decide) (by decide)
    segment29_1_eq primes29_2_eq

private def primes29_0 : List ℕ := segment29_0 ++ primes29_1

private theorem primes29_0_eq : primesIn 76819 79549 = primes29_0 := by
  unfold primes29_0
  exact primesIn_join_checked (a := 76819) (b := 77019) (c := 79549)
    (xs := segment29_0) (ys := primes29_1) (by decide) (by decide)
    segment29_0_eq primes29_1_eq

private def lengths29 : List ℕ := [5, 3, 3, 2, 2, 1, 1, 3, 2, 1, 1, 2, 2, 1, 2, 2, 1, 4, 5, 1, 2, 7, 2, 1, 1, 5, 4, 7, 2, 3, 2, 1, 4, 5, 2, 1, 2, 2, 1, 2, 2, 2, 2, 1, 3, 3, 4, 1, 1, 1, 2, 5, 3, 3, 1, 2, 4, 2, 1, 1, 3, 1, 3, 3, 2, 1, 5, 1, 1, 3, 5, 1, 7, 1, 1, 2, 5, 2, 1, 3, 3, 1, 1, 2, 6, 4, 3, 1, 3, 3, 2, 3, 1, 3, 1, 3, 1, 1, 1, 2]

theorem clusterBlock29 :
    VerifiedClusterBlock ⟨2700, 76819, some 76801⟩ ⟨2800, 79549, some 79537⟩ := by
  refine ⟨primes29_0, lengths29, primes29_0_eq, ?_, by decide +kernel⟩
  exact (encodedLengths_eq 2700 100 (by decide) (by decide +kernel)).trans (by decide +kernel)
