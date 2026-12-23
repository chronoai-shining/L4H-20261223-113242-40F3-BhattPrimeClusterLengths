import Blocks

private def segment5_0 : List ℕ := [9923, 9929, 9931, 9941, 9949, 9967, 9973, 10007, 10009, 10037, 10039, 10061, 10067, 10069, 10079, 10091, 10093, 10099, 10103, 10111]

private theorem segment5_0_eq : primesIn 9923 10123 = segment5_0 := by decide +kernel

private def segment5_1 : List ℕ := [10133, 10139, 10141, 10151, 10159, 10163, 10169, 10177, 10181, 10193, 10211, 10223, 10243, 10247, 10253, 10259, 10267, 10271, 10273, 10289, 10301, 10303, 10313, 10321]

private theorem segment5_1_eq : primesIn 10123 10323 = segment5_1 := by decide +kernel

private def segment5_2 : List ℕ := [10331, 10333, 10337, 10343, 10357, 10369, 10391, 10399, 10427, 10429, 10433, 10453, 10457, 10459, 10463, 10477, 10487, 10499, 10501, 10513]

private theorem segment5_2_eq : primesIn 10323 10523 = segment5_2 := by decide +kernel

private def segment5_3 : List ℕ := [10529, 10531, 10559, 10567, 10589, 10597, 10601, 10607, 10613, 10627, 10631, 10639, 10651, 10657, 10663, 10667, 10687, 10691, 10709, 10711]

private theorem segment5_3_eq : primesIn 10523 10723 = segment5_3 := by decide +kernel

private def segment5_4 : List ℕ := [10723, 10729, 10733, 10739, 10753, 10771, 10781, 10789, 10799, 10831, 10837, 10847, 10853, 10859, 10861, 10867, 10883, 10889, 10891, 10903, 10909]

private theorem segment5_4_eq : primesIn 10723 10923 = segment5_4 := by decide +kernel

private def segment5_5 : List ℕ := [10937, 10939, 10949, 10957, 10973, 10979, 10987, 10993, 11003, 11027, 11047, 11057, 11059, 11069, 11071, 11083, 11087, 11093, 11113, 11117, 11119]

private theorem segment5_5_eq : primesIn 10923 11123 = segment5_5 := by decide +kernel

private def segment5_6 : List ℕ := [11131, 11149, 11159, 11161, 11171, 11173, 11177, 11197, 11213, 11239, 11243, 11251, 11257, 11261, 11273, 11279, 11287, 11299, 11311, 11317, 11321]

private theorem segment5_6_eq : primesIn 11123 11323 = segment5_6 := by decide +kernel

private def segment5_7 : List ℕ := [11329, 11351, 11353, 11369, 11383, 11393, 11399, 11411, 11423, 11437, 11443, 11447, 11467, 11471, 11483, 11489, 11491, 11497, 11503, 11519]

private theorem segment5_7_eq : primesIn 11323 11523 = segment5_7 := by decide +kernel

private def segment5_8 : List ℕ := [11527, 11549, 11551, 11579, 11587, 11593, 11597, 11617, 11621, 11633, 11657, 11677, 11681, 11689, 11699, 11701, 11717, 11719]

private theorem segment5_8_eq : primesIn 11523 11723 = segment5_8 := by decide +kernel

private def segment5_9 : List ℕ := [11731, 11743, 11777, 11779, 11783, 11789, 11801, 11807, 11813, 11821, 11827, 11831, 11833, 11839, 11863, 11867, 11887, 11897, 11903, 11909]

private theorem segment5_9_eq : primesIn 11723 11923 = segment5_9 := by decide +kernel

private def segment5_10 : List ℕ := [11923, 11927, 11933, 11939, 11941, 11953, 11959, 11969, 11971, 11981, 11987, 12007, 12011, 12037, 12041, 12043, 12049, 12071, 12073, 12097, 12101, 12107, 12109, 12113, 12119]

private theorem segment5_10_eq : primesIn 11923 12123 = segment5_10 := by decide +kernel

private def segment5_11 : List ℕ := [12143, 12149, 12157, 12161, 12163, 12197, 12203, 12211, 12227, 12239, 12241, 12251, 12253, 12263, 12269, 12277, 12281, 12289, 12301]

private theorem segment5_11_eq : primesIn 12123 12323 = segment5_11 := by decide +kernel

private def segment5_12 : List ℕ := [12323, 12329, 12343, 12347, 12373, 12377, 12379, 12391, 12401, 12409, 12413, 12421, 12433, 12437, 12451, 12457, 12473, 12479, 12487, 12491, 12497, 12503, 12511, 12517]

private theorem segment5_12_eq : primesIn 12323 12523 = segment5_12 := by decide +kernel

private def segment5_13 : List ℕ := [12527, 12539, 12541, 12547, 12553, 12569, 12577, 12583, 12589, 12601, 12611, 12613, 12619, 12637, 12641, 12647, 12653, 12659, 12671, 12689, 12697, 12703, 12713, 12721]

private theorem segment5_13_eq : primesIn 12523 12723 = segment5_13 := by decide +kernel

private def segment5_14 : List ℕ := [12739, 12743, 12757, 12763, 12781, 12791, 12799, 12809, 12821, 12823, 12829, 12841, 12853]

private theorem segment5_14_eq : primesIn 12723 12889 = segment5_14 := by decide +kernel

private def primes5_14 : List ℕ := segment5_14

private theorem primes5_14_eq : primesIn 12723 12889 = primes5_14 :=
  segment5_14_eq

private def primes5_13 : List ℕ := segment5_13 ++ primes5_14

private theorem primes5_13_eq : primesIn 12523 12889 = primes5_13 := by
  unfold primes5_13
  exact primesIn_join_checked (a := 12523) (b := 12723) (c := 12889)
    (xs := segment5_13) (ys := primes5_14) (by decide) (by decide)
    segment5_13_eq primes5_14_eq

private def primes5_12 : List ℕ := segment5_12 ++ primes5_13

private theorem primes5_12_eq : primesIn 12323 12889 = primes5_12 := by
  unfold primes5_12
  exact primesIn_join_checked (a := 12323) (b := 12523) (c := 12889)
    (xs := segment5_12) (ys := primes5_13) (by decide) (by decide)
    segment5_12_eq primes5_13_eq

private def primes5_11 : List ℕ := segment5_11 ++ primes5_12

private theorem primes5_11_eq : primesIn 12123 12889 = primes5_11 := by
  unfold primes5_11
  exact primesIn_join_checked (a := 12123) (b := 12323) (c := 12889)
    (xs := segment5_11) (ys := primes5_12) (by decide) (by decide)
    segment5_11_eq primes5_12_eq

private def primes5_10 : List ℕ := segment5_10 ++ primes5_11

private theorem primes5_10_eq : primesIn 11923 12889 = primes5_10 := by
  unfold primes5_10
  exact primesIn_join_checked (a := 11923) (b := 12123) (c := 12889)
    (xs := segment5_10) (ys := primes5_11) (by decide) (by decide)
    segment5_10_eq primes5_11_eq

private def primes5_9 : List ℕ := segment5_9 ++ primes5_10

private theorem primes5_9_eq : primesIn 11723 12889 = primes5_9 := by
  unfold primes5_9
  exact primesIn_join_checked (a := 11723) (b := 11923) (c := 12889)
    (xs := segment5_9) (ys := primes5_10) (by decide) (by decide)
    segment5_9_eq primes5_10_eq

private def primes5_8 : List ℕ := segment5_8 ++ primes5_9

private theorem primes5_8_eq : primesIn 11523 12889 = primes5_8 := by
  unfold primes5_8
  exact primesIn_join_checked (a := 11523) (b := 11723) (c := 12889)
    (xs := segment5_8) (ys := primes5_9) (by decide) (by decide)
    segment5_8_eq primes5_9_eq

private def primes5_7 : List ℕ := segment5_7 ++ primes5_8

private theorem primes5_7_eq : primesIn 11323 12889 = primes5_7 := by
  unfold primes5_7
  exact primesIn_join_checked (a := 11323) (b := 11523) (c := 12889)
    (xs := segment5_7) (ys := primes5_8) (by decide) (by decide)
    segment5_7_eq primes5_8_eq

private def primes5_6 : List ℕ := segment5_6 ++ primes5_7

private theorem primes5_6_eq : primesIn 11123 12889 = primes5_6 := by
  unfold primes5_6
  exact primesIn_join_checked (a := 11123) (b := 11323) (c := 12889)
    (xs := segment5_6) (ys := primes5_7) (by decide) (by decide)
    segment5_6_eq primes5_7_eq

private def primes5_5 : List ℕ := segment5_5 ++ primes5_6

private theorem primes5_5_eq : primesIn 10923 12889 = primes5_5 := by
  unfold primes5_5
  exact primesIn_join_checked (a := 10923) (b := 11123) (c := 12889)
    (xs := segment5_5) (ys := primes5_6) (by decide) (by decide)
    segment5_5_eq primes5_6_eq

private def primes5_4 : List ℕ := segment5_4 ++ primes5_5

private theorem primes5_4_eq : primesIn 10723 12889 = primes5_4 := by
  unfold primes5_4
  exact primesIn_join_checked (a := 10723) (b := 10923) (c := 12889)
    (xs := segment5_4) (ys := primes5_5) (by decide) (by decide)
    segment5_4_eq primes5_5_eq

private def primes5_3 : List ℕ := segment5_3 ++ primes5_4

private theorem primes5_3_eq : primesIn 10523 12889 = primes5_3 := by
  unfold primes5_3
  exact primesIn_join_checked (a := 10523) (b := 10723) (c := 12889)
    (xs := segment5_3) (ys := primes5_4) (by decide) (by decide)
    segment5_3_eq primes5_4_eq

private def primes5_2 : List ℕ := segment5_2 ++ primes5_3

private theorem primes5_2_eq : primesIn 10323 12889 = primes5_2 := by
  unfold primes5_2
  exact primesIn_join_checked (a := 10323) (b := 10523) (c := 12889)
    (xs := segment5_2) (ys := primes5_3) (by decide) (by decide)
    segment5_2_eq primes5_3_eq

private def primes5_1 : List ℕ := segment5_1 ++ primes5_2

private theorem primes5_1_eq : primesIn 10123 12889 = primes5_1 := by
  unfold primes5_1
  exact primesIn_join_checked (a := 10123) (b := 10323) (c := 12889)
    (xs := segment5_1) (ys := primes5_2) (by decide) (by decide)
    segment5_1_eq primes5_2_eq

private def primes5_0 : List ℕ := segment5_0 ++ primes5_1

private theorem primes5_0_eq : primesIn 9923 12889 = primes5_0 := by
  unfold primes5_0
  exact primesIn_join_checked (a := 9923) (b := 10123) (c := 12889)
    (xs := segment5_0) (ys := primes5_1) (by decide) (by decide)
    segment5_0_eq primes5_1_eq

private def lengths5 : List ℕ := [5, 2, 2, 2, 4, 5, 9, 1, 1, 1, 7, 1, 8, 1, 1, 2, 3, 4, 2, 2, 1, 2, 2, 5, 3, 4, 2, 2, 4, 1, 4, 7, 3, 2, 4, 5, 1, 5, 3, 3, 1, 6, 1, 1, 5, 3, 1, 4, 2, 1, 3, 1, 1, 3, 2, 5, 2, 2, 4, 2, 1, 1, 5, 2, 1, 1, 4, 8, 2, 4, 5, 6, 2, 4, 2, 6, 5, 3, 1, 9, 1, 2, 2, 3, 5, 2, 2, 9, 4, 4, 4, 5, 1, 5, 2, 2, 4, 3, 1, 1]

theorem clusterBlock5 :
    VerifiedClusterBlock ⟨300, 9923, some 9907⟩ ⟨400, 12889, some 12853⟩ := by
  refine ⟨primes5_0, lengths5, primes5_0_eq, ?_, by decide +kernel⟩
  exact (encodedLengths_eq 300 100 (by decide) (by decide +kernel)).trans (by decide +kernel)

private def segment6_0 : List ℕ := [12889, 12893, 12899, 12907, 12911, 12917, 12919, 12923, 12941, 12953, 12959, 12967, 12973, 12979, 12983, 13001, 13003, 13007, 13009, 13033, 13037, 13043, 13049, 13063]

private theorem segment6_0_eq : primesIn 12889 13089 = segment6_0 := by decide +kernel

private def segment6_1 : List ℕ := [13093, 13099, 13103, 13109, 13121, 13127, 13147, 13151, 13159, 13163, 13171, 13177, 13183, 13187, 13217, 13219, 13229, 13241, 13249, 13259, 13267]

private theorem segment6_1_eq : primesIn 13089 13289 = segment6_1 := by decide +kernel

private def segment6_2 : List ℕ := [13291, 13297, 13309, 13313, 13327, 13331, 13337, 13339, 13367, 13381, 13397, 13399, 13411, 13417, 13421, 13441, 13451, 13457, 13463, 13469, 13477, 13487]

private theorem segment6_2_eq : primesIn 13289 13489 = segment6_2 := by decide +kernel

private def segment6_3 : List ℕ := [13499, 13513, 13523, 13537, 13553, 13567, 13577, 13591, 13597, 13613, 13619, 13627, 13633, 13649, 13669, 13679, 13681, 13687]

private theorem segment6_3_eq : primesIn 13489 13689 = segment6_3 := by decide +kernel

private def segment6_4 : List ℕ := [13691, 13693, 13697, 13709, 13711, 13721, 13723, 13729, 13751, 13757, 13759, 13763, 13781, 13789, 13799, 13807, 13829, 13831, 13841, 13859, 13873, 13877, 13879, 13883]

private theorem segment6_4_eq : primesIn 13689 13889 = segment6_4 := by decide +kernel

private def segment6_5 : List ℕ := [13901, 13903, 13907, 13913, 13921, 13931, 13933, 13963, 13967, 13997, 13999, 14009, 14011, 14029, 14033, 14051, 14057, 14071, 14081, 14083, 14087]

private theorem segment6_5_eq : primesIn 13889 14089 = segment6_5 := by decide +kernel

private def segment6_6 : List ℕ := [14107, 14143, 14149, 14153, 14159, 14173, 14177, 14197, 14207, 14221, 14243, 14249, 14251, 14281]

private theorem segment6_6_eq : primesIn 14089 14289 = segment6_6 := by decide +kernel

private def segment6_7 : List ℕ := [14293, 14303, 14321, 14323, 14327, 14341, 14347, 14369, 14387, 14389, 14401, 14407, 14411, 14419, 14423, 14431, 14437, 14447, 14449, 14461, 14479]

private theorem segment6_7_eq : primesIn 14289 14489 = segment6_7 := by decide +kernel

private def segment6_8 : List ℕ := [14489, 14503, 14519, 14533, 14537, 14543, 14549, 14551, 14557, 14561, 14563, 14591, 14593, 14621, 14627, 14629, 14633, 14639, 14653, 14657, 14669, 14683]

private theorem segment6_8_eq : primesIn 14489 14689 = segment6_8 := by decide +kernel

private def segment6_9 : List ℕ := [14699, 14713, 14717, 14723, 14731, 14737, 14741, 14747, 14753, 14759, 14767, 14771, 14779, 14783, 14797, 14813, 14821, 14827, 14831, 14843, 14851, 14867, 14869, 14879, 14887]

private theorem segment6_9_eq : primesIn 14689 14889 = segment6_9 := by decide +kernel

private def segment6_10 : List ℕ := [14891, 14897, 14923, 14929, 14939, 14947, 14951, 14957, 14969, 14983, 15013, 15017, 15031, 15053, 15061, 15073, 15077, 15083]

private theorem segment6_10_eq : primesIn 14889 15089 = segment6_10 := by decide +kernel

private def segment6_11 : List ℕ := [15091, 15101, 15107, 15121, 15131, 15137, 15139, 15149, 15161, 15173, 15187, 15193, 15199, 15217, 15227, 15233, 15241, 15259, 15263, 15269, 15271, 15277, 15287]

private theorem segment6_11_eq : primesIn 15089 15289 = segment6_11 := by decide +kernel

private def segment6_12 : List ℕ := [15289, 15299, 15307, 15313, 15319, 15329, 15331, 15349, 15359, 15361, 15373, 15377, 15383, 15391, 15401, 15413, 15427, 15439, 15443, 15451, 15461, 15467, 15473]

private theorem segment6_12_eq : primesIn 15289 15489 = segment6_12 := by decide +kernel

private def segment6_13 : List ℕ := [15493, 15497, 15511, 15527, 15541, 15551, 15559, 15569, 15581, 15583, 15601, 15607, 15619, 15629, 15641, 15643, 15647, 15649, 15661, 15667, 15671, 15679, 15683]

private theorem segment6_13_eq : primesIn 15489 15689 = segment6_13 := by decide +kernel

private def segment6_14 : List ℕ := [15727, 15731, 15733, 15737, 15739, 15749, 15761, 15767, 15773, 15787, 15791, 15797, 15803, 15809, 15817, 15823, 15859]

private theorem segment6_14_eq : primesIn 15689 15877 = segment6_14 := by decide +kernel

private def primes6_14 : List ℕ := segment6_14

private theorem primes6_14_eq : primesIn 15689 15877 = primes6_14 :=
  segment6_14_eq

private def primes6_13 : List ℕ := segment6_13 ++ primes6_14

private theorem primes6_13_eq : primesIn 15489 15877 = primes6_13 := by
  unfold primes6_13
  exact primesIn_join_checked (a := 15489) (b := 15689) (c := 15877)
    (xs := segment6_13) (ys := primes6_14) (by decide) (by decide)
    segment6_13_eq primes6_14_eq

private def primes6_12 : List ℕ := segment6_12 ++ primes6_13

private theorem primes6_12_eq : primesIn 15289 15877 = primes6_12 := by
  unfold primes6_12
  exact primesIn_join_checked (a := 15289) (b := 15489) (c := 15877)
    (xs := segment6_12) (ys := primes6_13) (by decide) (by decide)
    segment6_12_eq primes6_13_eq

private def primes6_11 : List ℕ := segment6_11 ++ primes6_12

private theorem primes6_11_eq : primesIn 15089 15877 = primes6_11 := by
  unfold primes6_11
  exact primesIn_join_checked (a := 15089) (b := 15289) (c := 15877)
    (xs := segment6_11) (ys := primes6_12) (by decide) (by decide)
    segment6_11_eq primes6_12_eq

private def primes6_10 : List ℕ := segment6_10 ++ primes6_11

private theorem primes6_10_eq : primesIn 14889 15877 = primes6_10 := by
  unfold primes6_10
  exact primesIn_join_checked (a := 14889) (b := 15089) (c := 15877)
    (xs := segment6_10) (ys := primes6_11) (by decide) (by decide)
    segment6_10_eq primes6_11_eq

private def primes6_9 : List ℕ := segment6_9 ++ primes6_10

private theorem primes6_9_eq : primesIn 14689 15877 = primes6_9 := by
  unfold primes6_9
  exact primesIn_join_checked (a := 14689) (b := 14889) (c := 15877)
    (xs := segment6_9) (ys := primes6_10) (by decide) (by decide)
    segment6_9_eq primes6_10_eq

private def primes6_8 : List ℕ := segment6_8 ++ primes6_9

private theorem primes6_8_eq : primesIn 14489 15877 = primes6_8 := by
  unfold primes6_8
  exact primesIn_join_checked (a := 14489) (b := 14689) (c := 15877)
    (xs := segment6_8) (ys := primes6_9) (by decide) (by decide)
    segment6_8_eq primes6_9_eq

private def primes6_7 : List ℕ := segment6_7 ++ primes6_8

private theorem primes6_7_eq : primesIn 14289 15877 = primes6_7 := by
  unfold primes6_7
  exact primesIn_join_checked (a := 14289) (b := 14489) (c := 15877)
    (xs := segment6_7) (ys := primes6_8) (by decide) (by decide)
    segment6_7_eq primes6_8_eq

private def primes6_6 : List ℕ := segment6_6 ++ primes6_7

private theorem primes6_6_eq : primesIn 14089 15877 = primes6_6 := by
  unfold primes6_6
  exact primesIn_join_checked (a := 14089) (b := 14289) (c := 15877)
    (xs := segment6_6) (ys := primes6_7) (by decide) (by decide)
    segment6_6_eq primes6_7_eq

private def primes6_5 : List ℕ := segment6_5 ++ primes6_6

private theorem primes6_5_eq : primesIn 13889 15877 = primes6_5 := by
  unfold primes6_5
  exact primesIn_join_checked (a := 13889) (b := 14089) (c := 15877)
    (xs := segment6_5) (ys := primes6_6) (by decide) (by decide)
    segment6_5_eq primes6_6_eq

private def primes6_4 : List ℕ := segment6_4 ++ primes6_5

private theorem primes6_4_eq : primesIn 13689 15877 = primes6_4 := by
  unfold primes6_4
  exact primesIn_join_checked (a := 13689) (b := 13889) (c := 15877)
    (xs := segment6_4) (ys := primes6_5) (by decide) (by decide)
    segment6_4_eq primes6_5_eq

private def primes6_3 : List ℕ := segment6_3 ++ primes6_4

private theorem primes6_3_eq : primesIn 13489 15877 = primes6_3 := by
  unfold primes6_3
  exact primesIn_join_checked (a := 13489) (b := 13689) (c := 15877)
    (xs := segment6_3) (ys := primes6_4) (by decide) (by decide)
    segment6_3_eq primes6_4_eq

private def primes6_2 : List ℕ := segment6_2 ++ primes6_3

private theorem primes6_2_eq : primesIn 13289 15877 = primes6_2 := by
  unfold primes6_2
  exact primesIn_join_checked (a := 13289) (b := 13489) (c := 15877)
    (xs := segment6_2) (ys := primes6_3) (by decide) (by decide)
    segment6_2_eq primes6_3_eq

private def primes6_1 : List ℕ := segment6_1 ++ primes6_2

private theorem primes6_1_eq : primesIn 13089 15877 = primes6_1 := by
  unfold primes6_1
  exact primesIn_join_checked (a := 13089) (b := 13289) (c := 15877)
    (xs := segment6_1) (ys := primes6_2) (by decide) (by decide)
    segment6_1_eq primes6_2_eq

private def primes6_0 : List ℕ := segment6_0 ++ primes6_1

private theorem primes6_0_eq : primesIn 12889 15877 = primes6_0 := by
  unfold primes6_0
  exact primesIn_join_checked (a := 12889) (b := 13089) (c := 15877)
    (xs := segment6_0) (ys := primes6_1) (by decide) (by decide)
    segment6_0_eq primes6_1_eq

private def lengths6 : List ℕ := [8, 1, 6, 4, 4, 1, 4, 2, 8, 3, 4, 2, 2, 4, 1, 1, 2, 3, 7, 1, 2, 1, 1, 2, 2, 4, 1, 7, 5, 4, 4, 3, 1, 4, 7, 2, 4, 2, 2, 4, 1, 4, 2, 2, 1, 3, 1, 2, 3, 2, 1, 2, 9, 1, 2, 1, 1, 8, 2, 5, 2, 1, 1, 1, 13, 1, 4, 2, 6, 6, 1, 1, 2, 1, 2, 6, 5, 1, 1, 3, 4, 13, 3, 5, 1, 1, 6, 2, 1, 1, 4, 2, 2, 2, 4, 5, 6, 3, 7, 1]

theorem clusterBlock6 :
    VerifiedClusterBlock ⟨400, 12889, some 12853⟩ ⟨500, 15877, some 15859⟩ := by
  refine ⟨primes6_0, lengths6, primes6_0_eq, ?_, by decide +kernel⟩
  exact (encodedLengths_eq 400 100 (by decide) (by decide +kernel)).trans (by decide +kernel)

private def segment7_0 : List ℕ := [15877, 15881, 15887, 15889, 15901, 15907, 15913, 15919, 15923, 15937, 15959, 15971, 15973, 15991, 16001, 16007, 16033, 16057, 16061, 16063, 16067, 16069, 16073]

private theorem segment7_0_eq : primesIn 15877 16077 = segment7_0 := by decide +kernel

private def segment7_1 : List ℕ := [16087, 16091, 16097, 16103, 16111, 16127, 16139, 16141, 16183, 16187, 16189, 16193, 16217, 16223, 16229, 16231, 16249, 16253, 16267, 16273]

private theorem segment7_1_eq : primesIn 16077 16277 = segment7_1 := by decide +kernel

private def segment7_2 : List ℕ := [16301, 16319, 16333, 16339, 16349, 16361, 16363, 16369, 16381, 16411, 16417, 16421, 16427, 16433, 16447, 16451, 16453]

private theorem segment7_2_eq : primesIn 16277 16477 = segment7_2 := by decide +kernel

private def segment7_3 : List ℕ := [16477, 16481, 16487, 16493, 16519, 16529, 16547, 16553, 16561, 16567, 16573, 16603, 16607, 16619, 16631, 16633, 16649, 16651, 16657, 16661, 16673]

private theorem segment7_3_eq : primesIn 16477 16677 = segment7_3 := by decide +kernel

private def segment7_4 : List ℕ := [16691, 16693, 16699, 16703, 16729, 16741, 16747, 16759, 16763, 16787, 16811, 16823, 16829, 16831, 16843, 16871]

private theorem segment7_4_eq : primesIn 16677 16877 = segment7_4 := by decide +kernel

private def segment7_5 : List ℕ := [16879, 16883, 16889, 16901, 16903, 16921, 16927, 16931, 16937, 16943, 16963, 16979, 16981, 16987, 16993, 17011, 17021, 17027, 17029, 17033, 17041, 17047, 17053]

private theorem segment7_5_eq : primesIn 16877 17077 = segment7_5 := by decide +kernel

private def segment7_6 : List ℕ := [17077, 17093, 17099, 17107, 17117, 17123, 17137, 17159, 17167, 17183, 17189, 17191, 17203, 17207, 17209, 17231, 17239, 17257]

private theorem segment7_6_eq : primesIn 17077 17277 = segment7_6 := by decide +kernel

private def segment7_7 : List ℕ := [17291, 17293, 17299, 17317, 17321, 17327, 17333, 17341, 17351, 17359, 17377, 17383, 17387, 17389, 17393, 17401, 17417, 17419, 17431, 17443, 17449, 17467, 17471]

private theorem segment7_7_eq : primesIn 17277 17477 = segment7_7 := by decide +kernel

private def segment7_8 : List ℕ := [17477, 17483, 17489, 17491, 17497, 17509, 17519, 17539, 17551, 17569, 17573, 17579, 17581, 17597, 17599, 17609, 17623, 17627, 17657, 17659, 17669]

private theorem segment7_8_eq : primesIn 17477 17677 = segment7_8 := by decide +kernel

private def segment7_9 : List ℕ := [17681, 17683, 17707, 17713, 17729, 17737, 17747, 17749, 17761, 17783, 17789, 17791, 17807, 17827, 17837, 17839, 17851, 17863]

private theorem segment7_9_eq : primesIn 17677 17877 = segment7_9 := by decide +kernel

private def segment7_10 : List ℕ := [17881, 17891, 17903, 17909, 17911, 17921, 17923, 17929, 17939, 17957, 17959, 17971, 17977, 17981, 17987, 17989, 18013, 18041, 18043, 18047, 18049, 18059, 18061]

private theorem segment7_10_eq : primesIn 17877 18077 = segment7_10 := by decide +kernel

private def segment7_11 : List ℕ := [18077, 18089, 18097, 18119, 18121, 18127, 18131, 18133, 18143, 18149, 18169, 18181, 18191, 18199, 18211, 18217, 18223, 18229, 18233, 18251, 18253, 18257, 18269]

private theorem segment7_11_eq : primesIn 18077 18277 = segment7_11 := by decide +kernel

private def segment7_12 : List ℕ := [18287, 18289, 18301, 18307, 18311, 18313, 18329, 18341, 18353, 18367, 18371, 18379, 18397, 18401, 18413, 18427, 18433, 18439, 18443, 18451, 18457, 18461]

private theorem segment7_12_eq : primesIn 18277 18477 = segment7_12 := by decide +kernel

private def segment7_13 : List ℕ := [18481, 18493, 18503]

private theorem segment7_13_eq : primesIn 18477 18517 = segment7_13 := by decide +kernel

private def primes7_13 : List ℕ := segment7_13

private theorem primes7_13_eq : primesIn 18477 18517 = primes7_13 :=
  segment7_13_eq

private def primes7_12 : List ℕ := segment7_12 ++ primes7_13

private theorem primes7_12_eq : primesIn 18277 18517 = primes7_12 := by
  unfold primes7_12
  exact primesIn_join_checked (a := 18277) (b := 18477) (c := 18517)
    (xs := segment7_12) (ys := primes7_13) (by decide) (by decide)
    segment7_12_eq primes7_13_eq

private def primes7_11 : List ℕ := segment7_11 ++ primes7_12

private theorem primes7_11_eq : primesIn 18077 18517 = primes7_11 := by
  unfold primes7_11
  exact primesIn_join_checked (a := 18077) (b := 18277) (c := 18517)
    (xs := segment7_11) (ys := primes7_12) (by decide) (by decide)
    segment7_11_eq primes7_12_eq

private def primes7_10 : List ℕ := segment7_10 ++ primes7_11

private theorem primes7_10_eq : primesIn 17877 18517 = primes7_10 := by
  unfold primes7_10
  exact primesIn_join_checked (a := 17877) (b := 18077) (c := 18517)
    (xs := segment7_10) (ys := primes7_11) (by decide) (by decide)
    segment7_10_eq primes7_11_eq

private def primes7_9 : List ℕ := segment7_9 ++ primes7_10

private theorem primes7_9_eq : primesIn 17677 18517 = primes7_9 := by
  unfold primes7_9
  exact primesIn_join_checked (a := 17677) (b := 17877) (c := 18517)
    (xs := segment7_9) (ys := primes7_10) (by decide) (by decide)
    segment7_9_eq primes7_10_eq

private def primes7_8 : List ℕ := segment7_8 ++ primes7_9

private theorem primes7_8_eq : primesIn 17477 18517 = primes7_8 := by
  unfold primes7_8
  exact primesIn_join_checked (a := 17477) (b := 17677) (c := 18517)
    (xs := segment7_8) (ys := primes7_9) (by decide) (by decide)
    segment7_8_eq primes7_9_eq

private def primes7_7 : List ℕ := segment7_7 ++ primes7_8

private theorem primes7_7_eq : primesIn 17277 18517 = primes7_7 := by
  unfold primes7_7
  exact primesIn_join_checked (a := 17277) (b := 17477) (c := 18517)
    (xs := segment7_7) (ys := primes7_8) (by decide) (by decide)
    segment7_7_eq primes7_8_eq

private def primes7_6 : List ℕ := segment7_6 ++ primes7_7

private theorem primes7_6_eq : primesIn 17077 18517 = primes7_6 := by
  unfold primes7_6
  exact primesIn_join_checked (a := 17077) (b := 17277) (c := 18517)
    (xs := segment7_6) (ys := primes7_7) (by decide) (by decide)
    segment7_6_eq primes7_7_eq

private def primes7_5 : List ℕ := segment7_5 ++ primes7_6

private theorem primes7_5_eq : primesIn 16877 18517 = primes7_5 := by
  unfold primes7_5
  exact primesIn_join_checked (a := 16877) (b := 17077) (c := 18517)
    (xs := segment7_5) (ys := primes7_6) (by decide) (by decide)
    segment7_5_eq primes7_6_eq

private def primes7_4 : List ℕ := segment7_4 ++ primes7_5

private theorem primes7_4_eq : primesIn 16677 18517 = primes7_4 := by
  unfold primes7_4
  exact primesIn_join_checked (a := 16677) (b := 16877) (c := 18517)
    (xs := segment7_4) (ys := primes7_5) (by decide) (by decide)
    segment7_4_eq primes7_5_eq

private def primes7_3 : List ℕ := segment7_3 ++ primes7_4

private theorem primes7_3_eq : primesIn 16477 18517 = primes7_3 := by
  unfold primes7_3
  exact primesIn_join_checked (a := 16477) (b := 16677) (c := 18517)
    (xs := segment7_3) (ys := primes7_4) (by decide) (by decide)
    segment7_3_eq primes7_4_eq

private def primes7_2 : List ℕ := segment7_2 ++ primes7_3

private theorem primes7_2_eq : primesIn 16277 18517 = primes7_2 := by
  unfold primes7_2
  exact primesIn_join_checked (a := 16277) (b := 16477) (c := 18517)
    (xs := segment7_2) (ys := primes7_3) (by decide) (by decide)
    segment7_2_eq primes7_3_eq

private def primes7_1 : List ℕ := segment7_1 ++ primes7_2

private theorem primes7_1_eq : primesIn 16077 18517 = primes7_1 := by
  unfold primes7_1
  exact primesIn_join_checked (a := 16077) (b := 16277) (c := 18517)
    (xs := segment7_1) (ys := primes7_2) (by decide) (by decide)
    segment7_1_eq primes7_2_eq

private def primes7_0 : List ℕ := segment7_0 ++ primes7_1

private theorem primes7_0_eq : primesIn 15877 18517 = primes7_0 := by
  unfold primes7_0
  exact primesIn_join_checked (a := 15877) (b := 16077) (c := 18517)
    (xs := segment7_0) (ys := primes7_1) (by decide) (by decide)
    segment7_0_eq primes7_1_eq

private def lengths7 : List ℕ := [4, 5, 1, 1, 2, 3, 1, 6, 5, 1, 2, 4, 4, 2, 2, 1, 1, 3, 3, 1, 5, 3, 4, 2, 5, 2, 1, 2, 4, 1, 4, 1, 2, 2, 1, 1, 3, 1, 4, 2, 5, 1, 4, 8, 1, 5, 1, 2, 3, 3, 2, 1, 3, 7, 6, 2, 1, 2, 7, 2, 1, 1, 4, 3, 2, 3, 2, 2, 4, 1, 3, 1, 3, 1, 1, 2, 7, 2, 5, 1, 6, 1, 2, 7, 1, 3, 5, 3, 1, 2, 4, 1, 1, 1, 3, 2, 1, 7, 1, 2]

theorem clusterBlock7 :
    VerifiedClusterBlock ⟨500, 15877, some 15859⟩ ⟨600, 18517, some 18503⟩ := by
  refine ⟨primes7_0, lengths7, primes7_0_eq, ?_, by decide +kernel⟩
  exact (encodedLengths_eq 500 100 (by decide) (by decide +kernel)).trans (by decide +kernel)

private def segment8_0 : List ℕ := [18517, 18521, 18523, 18539, 18541, 18553, 18583, 18587, 18593, 18617, 18637, 18661, 18671, 18679, 18691, 18701, 18713]

private theorem segment8_0_eq : primesIn 18517 18717 = segment8_0 := by decide +kernel

private def segment8_1 : List ℕ := [18719, 18731, 18743, 18749, 18757, 18773, 18787, 18793, 18797, 18803, 18839, 18859, 18869, 18899, 18911, 18913]

private theorem segment8_1_eq : primesIn 18717 18917 = segment8_1 := by decide +kernel

private def segment8_2 : List ℕ := [18917, 18919, 18947, 18959, 18973, 18979, 19001, 19009, 19013, 19031, 19037, 19051, 19069, 19073, 19079, 19081, 19087]

private theorem segment8_2_eq : primesIn 18917 19117 = segment8_2 := by decide +kernel

private def segment8_3 : List ℕ := [19121, 19139, 19141, 19157, 19163, 19181, 19183, 19207, 19211, 19213, 19219, 19231, 19237, 19249, 19259, 19267, 19273, 19289, 19301, 19309]

private theorem segment8_3_eq : primesIn 19117 19317 = segment8_3 := by decide +kernel

private def segment8_4 : List ℕ := [19319, 19333, 19373, 19379, 19381, 19387, 19391, 19403, 19417, 19421, 19423, 19427, 19429, 19433, 19441, 19447, 19457, 19463, 19469, 19471, 19477, 19483, 19489, 19501, 19507]

private theorem segment8_4_eq : primesIn 19317 19517 = segment8_4 := by decide +kernel

private def segment8_5 : List ℕ := [19531, 19541, 19543, 19553, 19559, 19571, 19577, 19583, 19597, 19603, 19609, 19661, 19681, 19687, 19697, 19699, 19709]

private theorem segment8_5_eq : primesIn 19517 19717 = segment8_5 := by decide +kernel

private def segment8_6 : List ℕ := [19717, 19727, 19739, 19751, 19753, 19759, 19763, 19777, 19793, 19801, 19813, 19819, 19841, 19843, 19853, 19861, 19867, 19889, 19891, 19913]

private theorem segment8_6_eq : primesIn 19717 19917 = segment8_6 := by decide +kernel

private def segment8_7 : List ℕ := [19919, 19927, 19937, 19949, 19961, 19963, 19973, 19979, 19991, 19993, 19997, 20011, 20021, 20023, 20029, 20047, 20051, 20063, 20071, 20089, 20101, 20107, 20113]

private theorem segment8_7_eq : primesIn 19917 20117 = segment8_7 := by decide +kernel

private def segment8_8 : List ℕ := [20117, 20123, 20129, 20143, 20147, 20149, 20161, 20173, 20177, 20183, 20201, 20219, 20231, 20233, 20249, 20261, 20269, 20287, 20297]

private theorem segment8_8_eq : primesIn 20117 20317 = segment8_8 := by decide +kernel

private def segment8_9 : List ℕ := [20323, 20327, 20333, 20341, 20347, 20353, 20357, 20359, 20369, 20389, 20393, 20399, 20407, 20411, 20431, 20441, 20443, 20477, 20479, 20483, 20507, 20509]

private theorem segment8_9_eq : primesIn 20317 20517 = segment8_9 := by decide +kernel

private def segment8_10 : List ℕ := [20521, 20533, 20543, 20549, 20551, 20563, 20593, 20599, 20611, 20627, 20639, 20641, 20663, 20681, 20693, 20707]

private theorem segment8_10_eq : primesIn 20517 20717 = segment8_10 := by decide +kernel

private def segment8_11 : List ℕ := [20717, 20719, 20731, 20743, 20747, 20749, 20753, 20759, 20771, 20773, 20789, 20807, 20809, 20849, 20857, 20873, 20879, 20887, 20897, 20899, 20903]

private theorem segment8_11_eq : primesIn 20717 20917 = segment8_11 := by decide +kernel

private def segment8_12 : List ℕ := [20921, 20929, 20939, 20947, 20959, 20963, 20981, 20983, 21001, 21011, 21013, 21017, 21019, 21023, 21031, 21059, 21061, 21067, 21089, 21101, 21107]

private theorem segment8_12_eq : primesIn 20917 21117 = segment8_12 := by decide +kernel

private def segment8_13 : List ℕ := [21121, 21139, 21143, 21149, 21157, 21163, 21169, 21179, 21187, 21191, 21193]

private theorem segment8_13_eq : primesIn 21117 21211 = segment8_13 := by decide +kernel

private def primes8_13 : List ℕ := segment8_13

private theorem primes8_13_eq : primesIn 21117 21211 = primes8_13 :=
  segment8_13_eq

private def primes8_12 : List ℕ := segment8_12 ++ primes8_13

private theorem primes8_12_eq : primesIn 20917 21211 = primes8_12 := by
  unfold primes8_12
  exact primesIn_join_checked (a := 20917) (b := 21117) (c := 21211)
    (xs := segment8_12) (ys := primes8_13) (by decide) (by decide)
    segment8_12_eq primes8_13_eq

private def primes8_11 : List ℕ := segment8_11 ++ primes8_12

private theorem primes8_11_eq : primesIn 20717 21211 = primes8_11 := by
  unfold primes8_11
  exact primesIn_join_checked (a := 20717) (b := 20917) (c := 21211)
    (xs := segment8_11) (ys := primes8_12) (by decide) (by decide)
    segment8_11_eq primes8_12_eq

private def primes8_10 : List ℕ := segment8_10 ++ primes8_11

private theorem primes8_10_eq : primesIn 20517 21211 = primes8_10 := by
  unfold primes8_10
  exact primesIn_join_checked (a := 20517) (b := 20717) (c := 21211)
    (xs := segment8_10) (ys := primes8_11) (by decide) (by decide)
    segment8_10_eq primes8_11_eq

private def primes8_9 : List ℕ := segment8_9 ++ primes8_10

private theorem primes8_9_eq : primesIn 20317 21211 = primes8_9 := by
  unfold primes8_9
  exact primesIn_join_checked (a := 20317) (b := 20517) (c := 21211)
    (xs := segment8_9) (ys := primes8_10) (by decide) (by decide)
    segment8_9_eq primes8_10_eq

private def primes8_8 : List ℕ := segment8_8 ++ primes8_9

private theorem primes8_8_eq : primesIn 20117 21211 = primes8_8 := by
  unfold primes8_8
  exact primesIn_join_checked (a := 20117) (b := 20317) (c := 21211)
    (xs := segment8_8) (ys := primes8_9) (by decide) (by decide)
    segment8_8_eq primes8_9_eq

private def primes8_7 : List ℕ := segment8_7 ++ primes8_8

private theorem primes8_7_eq : primesIn 19917 21211 = primes8_7 := by
  unfold primes8_7
  exact primesIn_join_checked (a := 19917) (b := 20117) (c := 21211)
    (xs := segment8_7) (ys := primes8_8) (by decide) (by decide)
    segment8_7_eq primes8_8_eq

private def primes8_6 : List ℕ := segment8_6 ++ primes8_7

private theorem primes8_6_eq : primesIn 19717 21211 = primes8_6 := by
  unfold primes8_6
  exact primesIn_join_checked (a := 19717) (b := 19917) (c := 21211)
    (xs := segment8_6) (ys := primes8_7) (by decide) (by decide)
    segment8_6_eq primes8_7_eq

private def primes8_5 : List ℕ := segment8_5 ++ primes8_6

private theorem primes8_5_eq : primesIn 19517 21211 = primes8_5 := by
  unfold primes8_5
  exact primesIn_join_checked (a := 19517) (b := 19717) (c := 21211)
    (xs := segment8_5) (ys := primes8_6) (by decide) (by decide)
    segment8_5_eq primes8_6_eq

private def primes8_4 : List ℕ := segment8_4 ++ primes8_5

private theorem primes8_4_eq : primesIn 19317 21211 = primes8_4 := by
  unfold primes8_4
  exact primesIn_join_checked (a := 19317) (b := 19517) (c := 21211)
    (xs := segment8_4) (ys := primes8_5) (by decide) (by decide)
    segment8_4_eq primes8_5_eq

private def primes8_3 : List ℕ := segment8_3 ++ primes8_4

private theorem primes8_3_eq : primesIn 19117 21211 = primes8_3 := by
  unfold primes8_3
  exact primesIn_join_checked (a := 19117) (b := 19317) (c := 21211)
    (xs := segment8_3) (ys := primes8_4) (by decide) (by decide)
    segment8_3_eq primes8_4_eq

private def primes8_2 : List ℕ := segment8_2 ++ primes8_3

private theorem primes8_2_eq : primesIn 18917 21211 = primes8_2 := by
  unfold primes8_2
  exact primesIn_join_checked (a := 18917) (b := 19117) (c := 21211)
    (xs := segment8_2) (ys := primes8_3) (by decide) (by decide)
    segment8_2_eq primes8_3_eq

private def primes8_1 : List ℕ := segment8_1 ++ primes8_2

private theorem primes8_1_eq : primesIn 18717 21211 = primes8_1 := by
  unfold primes8_1
  exact primesIn_join_checked (a := 18717) (b := 18917) (c := 21211)
    (xs := segment8_1) (ys := primes8_2) (by decide) (by decide)
    segment8_1_eq primes8_2_eq

private def primes8_0 : List ℕ := segment8_0 ++ primes8_1

private theorem primes8_0_eq : primesIn 18517 21211 = primes8_0 := by
  unfold primes8_0
  exact primesIn_join_checked (a := 18517) (b := 18717) (c := 21211)
    (xs := segment8_0) (ys := primes8_1) (by decide) (by decide)
    segment8_0_eq primes8_1_eq

private def lengths8 : List ℕ := [3, 2, 1, 3, 1, 1, 3, 2, 2, 1, 3, 1, 4, 1, 2, 1, 4, 1, 1, 2, 3, 2, 1, 5, 1, 2, 2, 2, 4, 2, 4, 1, 3, 1, 5, 1, 15, 2, 5, 3, 3, 1, 7, 1, 4, 1, 2, 2, 5, 2, 4, 1, 4, 3, 4, 2, 2, 1, 6, 3, 1, 3, 1, 1, 2, 1, 2, 2, 9, 5, 3, 3, 2, 1, 4, 1, 2, 1, 1, 2, 1, 1, 1, 3, 1, 5, 2, 1, 2, 2, 6, 4, 2, 2, 7, 3, 1, 2, 1, 10]

theorem clusterBlock8 :
    VerifiedClusterBlock ⟨600, 18517, some 18503⟩ ⟨700, 21211, some 21193⟩ := by
  refine ⟨primes8_0, lengths8, primes8_0_eq, ?_, by decide +kernel⟩
  exact (encodedLengths_eq 600 100 (by decide) (by decide +kernel)).trans (by decide +kernel)

private def segment9_0 : List ℕ := [21211, 21221, 21227, 21247, 21269, 21277, 21283, 21313, 21317, 21319, 21323, 21341, 21347, 21377, 21379, 21383, 21391, 21397, 21401, 21407]

private theorem segment9_0_eq : primesIn 21211 21411 = segment9_0 := by decide +kernel

private def segment9_1 : List ℕ := [21419, 21433, 21467, 21481, 21487, 21491, 21493, 21499, 21503, 21517, 21521, 21523, 21529, 21557, 21559, 21563, 21569, 21577, 21587, 21589, 21599, 21601]

private theorem segment9_1_eq : primesIn 21411 21611 = segment9_1 := by decide +kernel

private def segment9_2 : List ℕ := [21611, 21613, 21617, 21647, 21649, 21661, 21673, 21683, 21701, 21713, 21727, 21737, 21739, 21751, 21757, 21767, 21773, 21787, 21799, 21803]

private theorem segment9_2_eq : primesIn 21611 21811 = segment9_2 := by decide +kernel

private def segment9_3 : List ℕ := [21817, 21821, 21839, 21841, 21851, 21859, 21863, 21871, 21881, 21893, 21911, 21929, 21937, 21943, 21961, 21977, 21991, 21997, 22003]

private theorem segment9_3_eq : primesIn 21811 22011 = segment9_3 := by decide +kernel

private def segment9_4 : List ℕ := [22013, 22027, 22031, 22037, 22039, 22051, 22063, 22067, 22073, 22079, 22091, 22093, 22109, 22111, 22123, 22129, 22133, 22147, 22153, 22157, 22159, 22171, 22189, 22193]

private theorem segment9_4_eq : primesIn 22011 22211 = segment9_4 := by decide +kernel

private def segment9_5 : List ℕ := [22229, 22247, 22259, 22271, 22273, 22277, 22279, 22283, 22291, 22303, 22307, 22343, 22349, 22367, 22369, 22381, 22391, 22397, 22409]

private theorem segment9_5_eq : primesIn 22211 22411 = segment9_5 := by decide +kernel

private def segment9_6 : List ℕ := [22433, 22441, 22447, 22453, 22469, 22481, 22483, 22501, 22511, 22531, 22541, 22543, 22549, 22567, 22571, 22573]

private theorem segment9_6_eq : primesIn 22411 22611 = segment9_6 := by decide +kernel

private def segment9_7 : List ℕ := [22613, 22619, 22621, 22637, 22639, 22643, 22651, 22669, 22679, 22691, 22697, 22699, 22709, 22717, 22721, 22727, 22739, 22741, 22751, 22769, 22777, 22783, 22787, 22807]

private theorem segment9_7_eq : primesIn 22611 22811 = segment9_7 := by decide +kernel

private def segment9_8 : List ℕ := [22811, 22817, 22853, 22859, 22861, 22871, 22877, 22901, 22907, 22921, 22937, 22943, 22961, 22963, 22973, 22993, 23003]

private theorem segment9_8_eq : primesIn 22811 23011 = segment9_8 := by decide +kernel

private def segment9_9 : List ℕ := [23011, 23017, 23021, 23027, 23029, 23039, 23041, 23053, 23057, 23059, 23063, 23071, 23081, 23087, 23099, 23117, 23131, 23143, 23159, 23167, 23173, 23189, 23197, 23201, 23203, 23209]

private theorem segment9_9_eq : primesIn 23011 23211 = segment9_9 := by decide +kernel

private def segment9_10 : List ℕ := [23227, 23251, 23269, 23279, 23291, 23293, 23297, 23311, 23321, 23327, 23333, 23339, 23357, 23369, 23371, 23399]

private theorem segment9_10_eq : primesIn 23211 23411 = segment9_10 := by decide +kernel

private def segment9_11 : List ℕ := [23417, 23431, 23447, 23459, 23473, 23497, 23509, 23531, 23537, 23539, 23549, 23557, 23561, 23563, 23567, 23581, 23593, 23599, 23603, 23609]

private theorem segment9_11_eq : primesIn 23411 23611 = segment9_11 := by decide +kernel

private def segment9_12 : List ℕ := [23623, 23627, 23629, 23633, 23663, 23669, 23671, 23677, 23687, 23689, 23719, 23741, 23743, 23747, 23753, 23761, 23767, 23773, 23789, 23801]

private theorem segment9_12_eq : primesIn 23611 23811 = segment9_12 := by decide +kernel

private def segment9_13 : List ℕ := [23813, 23819, 23827, 23831, 23833, 23857, 23869, 23873, 23879, 23887, 23893, 23899, 23909, 23911, 23917]

private theorem segment9_13_eq : primesIn 23811 23929 = segment9_13 := by decide +kernel

private def primes9_13 : List ℕ := segment9_13

private theorem primes9_13_eq : primesIn 23811 23929 = primes9_13 :=
  segment9_13_eq

private def primes9_12 : List ℕ := segment9_12 ++ primes9_13

private theorem primes9_12_eq : primesIn 23611 23929 = primes9_12 := by
  unfold primes9_12
  exact primesIn_join_checked (a := 23611) (b := 23811) (c := 23929)
    (xs := segment9_12) (ys := primes9_13) (by decide) (by decide)
    segment9_12_eq primes9_13_eq

private def primes9_11 : List ℕ := segment9_11 ++ primes9_12

private theorem primes9_11_eq : primesIn 23411 23929 = primes9_11 := by
  unfold primes9_11
  exact primesIn_join_checked (a := 23411) (b := 23611) (c := 23929)
    (xs := segment9_11) (ys := primes9_12) (by decide) (by decide)
    segment9_11_eq primes9_12_eq

private def primes9_10 : List ℕ := segment9_10 ++ primes9_11

private theorem primes9_10_eq : primesIn 23211 23929 = primes9_10 := by
  unfold primes9_10
  exact primesIn_join_checked (a := 23211) (b := 23411) (c := 23929)
    (xs := segment9_10) (ys := primes9_11) (by decide) (by decide)
    segment9_10_eq primes9_11_eq

private def primes9_9 : List ℕ := segment9_9 ++ primes9_10

private theorem primes9_9_eq : primesIn 23011 23929 = primes9_9 := by
  unfold primes9_9
  exact primesIn_join_checked (a := 23011) (b := 23211) (c := 23929)
    (xs := segment9_9) (ys := primes9_10) (by decide) (by decide)
    segment9_9_eq primes9_10_eq

private def primes9_8 : List ℕ := segment9_8 ++ primes9_9

private theorem primes9_8_eq : primesIn 22811 23929 = primes9_8 := by
  unfold primes9_8
  exact primesIn_join_checked (a := 22811) (b := 23011) (c := 23929)
    (xs := segment9_8) (ys := primes9_9) (by decide) (by decide)
    segment9_8_eq primes9_9_eq

private def primes9_7 : List ℕ := segment9_7 ++ primes9_8

private theorem primes9_7_eq : primesIn 22611 23929 = primes9_7 := by
  unfold primes9_7
  exact primesIn_join_checked (a := 22611) (b := 22811) (c := 23929)
    (xs := segment9_7) (ys := primes9_8) (by decide) (by decide)
    segment9_7_eq primes9_8_eq

private def primes9_6 : List ℕ := segment9_6 ++ primes9_7

private theorem primes9_6_eq : primesIn 22411 23929 = primes9_6 := by
  unfold primes9_6
  exact primesIn_join_checked (a := 22411) (b := 22611) (c := 23929)
    (xs := segment9_6) (ys := primes9_7) (by decide) (by decide)
    segment9_6_eq primes9_7_eq

private def primes9_5 : List ℕ := segment9_5 ++ primes9_6

private theorem primes9_5_eq : primesIn 22211 23929 = primes9_5 := by
  unfold primes9_5
  exact primesIn_join_checked (a := 22211) (b := 22411) (c := 23929)
    (xs := segment9_5) (ys := primes9_6) (by decide) (by decide)
    segment9_5_eq primes9_6_eq

private def primes9_4 : List ℕ := segment9_4 ++ primes9_5

private theorem primes9_4_eq : primesIn 22011 23929 = primes9_4 := by
  unfold primes9_4
  exact primesIn_join_checked (a := 22011) (b := 22211) (c := 23929)
    (xs := segment9_4) (ys := primes9_5) (by decide) (by decide)
    segment9_4_eq primes9_5_eq

private def primes9_3 : List ℕ := segment9_3 ++ primes9_4

private theorem primes9_3_eq : primesIn 21811 23929 = primes9_3 := by
  unfold primes9_3
  exact primesIn_join_checked (a := 21811) (b := 22011) (c := 23929)
    (xs := segment9_3) (ys := primes9_4) (by decide) (by decide)
    segment9_3_eq primes9_4_eq

private def primes9_2 : List ℕ := segment9_2 ++ primes9_3

private theorem primes9_2_eq : primesIn 21611 23929 = primes9_2 := by
  unfold primes9_2
  exact primesIn_join_checked (a := 21611) (b := 21811) (c := 23929)
    (xs := segment9_2) (ys := primes9_3) (by decide) (by decide)
    segment9_2_eq primes9_3_eq

private def primes9_1 : List ℕ := segment9_1 ++ primes9_2

private theorem primes9_1_eq : primesIn 21411 23929 = primes9_1 := by
  unfold primes9_1
  exact primesIn_join_checked (a := 21411) (b := 21611) (c := 23929)
    (xs := segment9_1) (ys := primes9_2) (by decide) (by decide)
    segment9_1_eq primes9_2_eq

private def primes9_0 : List ℕ := segment9_0 ++ primes9_1

private theorem primes9_0_eq : primesIn 21211 23929 = primes9_0 := by
  unfold primes9_0
  exact primesIn_join_checked (a := 21211) (b := 21411) (c := 23929)
    (xs := segment9_0) (ys := primes9_1) (by decide) (by decide)
    segment9_0_eq primes9_1_eq

private def lengths9 : List ℕ := [3, 1, 3, 4, 2, 7, 1, 1, 1, 6, 4, 12, 2, 1, 2, 1, 1, 3, 4, 1, 2, 2, 7, 1, 1, 3, 1, 1, 4, 4, 1, 4, 2, 2, 3, 4, 1, 2, 1, 1, 1, 6, 2, 2, 2, 3, 1, 4, 1, 2, 2, 4, 3, 3, 4, 2, 7, 3, 4, 3, 5, 2, 1, 2, 3, 9, 7, 1, 1, 1, 1, 3, 5, 1, 1, 2, 3, 5, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 8, 1, 4, 4, 6, 1, 7, 1, 1, 5, 1, 9]

theorem clusterBlock9 :
    VerifiedClusterBlock ⟨700, 21211, some 21193⟩ ⟨800, 23929, some 23917⟩ := by
  refine ⟨primes9_0, lengths9, primes9_0_eq, ?_, by decide +kernel⟩
  exact (encodedLengths_eq 700 100 (by decide) (by decide +kernel)).trans (by decide +kernel)
