import Blocks

private def segment80_0 : List ℕ := [218509, 218513, 218521, 218527, 218531, 218549, 218551, 218579, 218591, 218599, 218611, 218623, 218627, 218629, 218641, 218651, 218657, 218677, 218681]

private theorem segment80_0_eq : primesIn 218509 218709 = segment80_0 := by decide +kernel

private def segment80_1 : List ℕ := [218711, 218717, 218719, 218723, 218737, 218749, 218761, 218783, 218797, 218809, 218819, 218833, 218839, 218843, 218849, 218857, 218873, 218887]

private theorem segment80_1_eq : primesIn 218709 218909 = segment80_1 := by decide +kernel

private def segment80_2 : List ℕ := [218923, 218941, 218947, 218963, 218969, 218971, 218987, 218989, 218993, 219001, 219017, 219019, 219031, 219041, 219053, 219059, 219071, 219083, 219091, 219097, 219103]

private theorem segment80_2_eq : primesIn 218909 219109 = segment80_2 := by decide +kernel

private def segment80_3 : List ℕ := [219119, 219133, 219143, 219169, 219187, 219217, 219223, 219251, 219277, 219281, 219293, 219301]

private theorem segment80_3_eq : primesIn 219109 219309 = segment80_3 := by decide +kernel

private def segment80_4 : List ℕ := [219311, 219313, 219353, 219361, 219371, 219377, 219389, 219407, 219409, 219433, 219437, 219451, 219463, 219467, 219491, 219503]

private theorem segment80_4_eq : primesIn 219309 219509 = segment80_4 := by decide +kernel

private def segment80_5 : List ℕ := [219517, 219523, 219529, 219533, 219547, 219577, 219587, 219599, 219607, 219613, 219619, 219629, 219647, 219649, 219677, 219679, 219683, 219689, 219707]

private theorem segment80_5_eq : primesIn 219509 219709 = segment80_5 := by decide +kernel

private def segment80_6 : List ℕ := [219721, 219727, 219731, 219749, 219757, 219761, 219763, 219767, 219787, 219797, 219799, 219809, 219823, 219829, 219839, 219847, 219851, 219871, 219881, 219889]

private theorem segment80_6_eq : primesIn 219709 219909 = segment80_6 := by decide +kernel

private def segment80_7 : List ℕ := [219911, 219917, 219931, 219937, 219941, 219943, 219953, 219959, 219971, 219977, 219979, 219983, 220009, 220013, 220019, 220021, 220057, 220063]

private theorem segment80_7_eq : primesIn 219909 220109 = segment80_7 := by decide +kernel

private def segment80_8 : List ℕ := [220123, 220141, 220147, 220151, 220163, 220169, 220177, 220189, 220217, 220243, 220279, 220291, 220301, 220307]

private theorem segment80_8_eq : primesIn 220109 220309 = segment80_8 := by decide +kernel

private def segment80_9 : List ℕ := [220327, 220333, 220351, 220357, 220361, 220369, 220373, 220391, 220399, 220403, 220411, 220421, 220447, 220469, 220471]

private theorem segment80_9_eq : primesIn 220309 220509 = segment80_9 := by decide +kernel

private def segment80_10 : List ℕ := [220511, 220513, 220529, 220537, 220543, 220553, 220559, 220573, 220579, 220589, 220613, 220663, 220667, 220673, 220681, 220687, 220699]

private theorem segment80_10_eq : primesIn 220509 220709 = segment80_10 := by decide +kernel

private def segment80_11 : List ℕ := [220709, 220721, 220747, 220757, 220771, 220783, 220789, 220793, 220807, 220811, 220841, 220859, 220861, 220873, 220877, 220879, 220889, 220897, 220901, 220903, 220907]

private theorem segment80_11_eq : primesIn 220709 220909 = segment80_11 := by decide +kernel

private def segment80_12 : List ℕ := [220919, 220931, 220933, 220939, 220973, 221021, 221047, 221059, 221069, 221071, 221077, 221083, 221087, 221093, 221101]

private theorem segment80_12_eq : primesIn 220909 221109 = segment80_12 := by decide +kernel

private def segment80_13 : List ℕ := [221159, 221171, 221173, 221197, 221201, 221203, 221209, 221219, 221227, 221233, 221239, 221251, 221261, 221281, 221303]

private theorem segment80_13_eq : primesIn 221109 221309 = segment80_13 := by decide +kernel

private def segment80_14 : List ℕ := [221311, 221317, 221327, 221393, 221399, 221401, 221411, 221413]

private theorem segment80_14_eq : primesIn 221309 221447 = segment80_14 := by decide +kernel

private def primes80_14 : List ℕ := segment80_14

private theorem primes80_14_eq : primesIn 221309 221447 = primes80_14 :=
  segment80_14_eq

private def primes80_13 : List ℕ := segment80_13 ++ primes80_14

private theorem primes80_13_eq : primesIn 221109 221447 = primes80_13 := by
  unfold primes80_13
  exact primesIn_join_checked (a := 221109) (b := 221309) (c := 221447)
    (xs := segment80_13) (ys := primes80_14) (by decide) (by decide)
    segment80_13_eq primes80_14_eq

private def primes80_12 : List ℕ := segment80_12 ++ primes80_13

private theorem primes80_12_eq : primesIn 220909 221447 = primes80_12 := by
  unfold primes80_12
  exact primesIn_join_checked (a := 220909) (b := 221109) (c := 221447)
    (xs := segment80_12) (ys := primes80_13) (by decide) (by decide)
    segment80_12_eq primes80_13_eq

private def primes80_11 : List ℕ := segment80_11 ++ primes80_12

private theorem primes80_11_eq : primesIn 220709 221447 = primes80_11 := by
  unfold primes80_11
  exact primesIn_join_checked (a := 220709) (b := 220909) (c := 221447)
    (xs := segment80_11) (ys := primes80_12) (by decide) (by decide)
    segment80_11_eq primes80_12_eq

private def primes80_10 : List ℕ := segment80_10 ++ primes80_11

private theorem primes80_10_eq : primesIn 220509 221447 = primes80_10 := by
  unfold primes80_10
  exact primesIn_join_checked (a := 220509) (b := 220709) (c := 221447)
    (xs := segment80_10) (ys := primes80_11) (by decide) (by decide)
    segment80_10_eq primes80_11_eq

private def primes80_9 : List ℕ := segment80_9 ++ primes80_10

private theorem primes80_9_eq : primesIn 220309 221447 = primes80_9 := by
  unfold primes80_9
  exact primesIn_join_checked (a := 220309) (b := 220509) (c := 221447)
    (xs := segment80_9) (ys := primes80_10) (by decide) (by decide)
    segment80_9_eq primes80_10_eq

private def primes80_8 : List ℕ := segment80_8 ++ primes80_9

private theorem primes80_8_eq : primesIn 220109 221447 = primes80_8 := by
  unfold primes80_8
  exact primesIn_join_checked (a := 220109) (b := 220309) (c := 221447)
    (xs := segment80_8) (ys := primes80_9) (by decide) (by decide)
    segment80_8_eq primes80_9_eq

private def primes80_7 : List ℕ := segment80_7 ++ primes80_8

private theorem primes80_7_eq : primesIn 219909 221447 = primes80_7 := by
  unfold primes80_7
  exact primesIn_join_checked (a := 219909) (b := 220109) (c := 221447)
    (xs := segment80_7) (ys := primes80_8) (by decide) (by decide)
    segment80_7_eq primes80_8_eq

private def primes80_6 : List ℕ := segment80_6 ++ primes80_7

private theorem primes80_6_eq : primesIn 219709 221447 = primes80_6 := by
  unfold primes80_6
  exact primesIn_join_checked (a := 219709) (b := 219909) (c := 221447)
    (xs := segment80_6) (ys := primes80_7) (by decide) (by decide)
    segment80_6_eq primes80_7_eq

private def primes80_5 : List ℕ := segment80_5 ++ primes80_6

private theorem primes80_5_eq : primesIn 219509 221447 = primes80_5 := by
  unfold primes80_5
  exact primesIn_join_checked (a := 219509) (b := 219709) (c := 221447)
    (xs := segment80_5) (ys := primes80_6) (by decide) (by decide)
    segment80_5_eq primes80_6_eq

private def primes80_4 : List ℕ := segment80_4 ++ primes80_5

private theorem primes80_4_eq : primesIn 219309 221447 = primes80_4 := by
  unfold primes80_4
  exact primesIn_join_checked (a := 219309) (b := 219509) (c := 221447)
    (xs := segment80_4) (ys := primes80_5) (by decide) (by decide)
    segment80_4_eq primes80_5_eq

private def primes80_3 : List ℕ := segment80_3 ++ primes80_4

private theorem primes80_3_eq : primesIn 219109 221447 = primes80_3 := by
  unfold primes80_3
  exact primesIn_join_checked (a := 219109) (b := 219309) (c := 221447)
    (xs := segment80_3) (ys := primes80_4) (by decide) (by decide)
    segment80_3_eq primes80_4_eq

private def primes80_2 : List ℕ := segment80_2 ++ primes80_3

private theorem primes80_2_eq : primesIn 218909 221447 = primes80_2 := by
  unfold primes80_2
  exact primesIn_join_checked (a := 218909) (b := 219109) (c := 221447)
    (xs := segment80_2) (ys := primes80_3) (by decide) (by decide)
    segment80_2_eq primes80_3_eq

private def primes80_1 : List ℕ := segment80_1 ++ primes80_2

private theorem primes80_1_eq : primesIn 218709 221447 = primes80_1 := by
  unfold primes80_1
  exact primesIn_join_checked (a := 218709) (b := 218909) (c := 221447)
    (xs := segment80_1) (ys := primes80_2) (by decide) (by decide)
    segment80_1_eq primes80_2_eq

private def primes80_0 : List ℕ := segment80_0 ++ primes80_1

private theorem primes80_0_eq : primesIn 218509 221447 = primes80_0 := by
  unfold primes80_0
  exact primesIn_join_checked (a := 218509) (b := 218709) (c := 221447)
    (xs := segment80_0) (ys := primes80_1) (by decide) (by decide)
    segment80_0_eq primes80_1_eq

private def lengths80 : List ℕ := [5, 2, 1, 2, 1, 3, 3, 2, 4, 1, 1, 1, 1, 1, 2, 5, 1, 1, 1, 2, 3, 4, 2, 2, 2, 1, 4, 1, 2, 1, 1, 2, 1, 2, 4, 4, 1, 2, 2, 1, 2, 1, 1, 4, 1, 2, 5, 2, 4, 1, 3, 5, 4, 5, 3, 2, 6, 4, 4, 2, 1, 3, 3, 1, 1, 1, 1, 3, 2, 5, 5, 1, 2, 2, 5, 3, 1, 5, 2, 1, 2, 1, 3, 2, 1, 2, 8, 1, 3, 1, 1, 1, 8, 1, 2, 8, 2, 1, 4, 5]

theorem clusterBlock80 :
    VerifiedClusterBlock ⟨7800, 218509, some 218479⟩ ⟨7900, 221447, some 221413⟩ := by
  refine ⟨primes80_0, lengths80, primes80_0_eq, ?_, by decide +kernel⟩
  exact (encodedLengths_eq 7800 100 (by decide) (by decide +kernel)).trans (by decide +kernel)

private def segment81_0 : List ℕ := [221447, 221453, 221461, 221471, 221477, 221489, 221497, 221509, 221537, 221539, 221549, 221567, 221581, 221587, 221603, 221621, 221623]

private theorem segment81_0_eq : primesIn 221447 221647 = segment81_0 := by decide +kernel

private def segment81_1 : List ℕ := [221653, 221657, 221659, 221671, 221677, 221707, 221713, 221717, 221719, 221723, 221729, 221737, 221747, 221773, 221797, 221807, 221813, 221827, 221831]

private theorem segment81_1_eq : primesIn 221647 221847 = segment81_1 := by decide +kernel

private def segment81_2 : List ℕ := [221849, 221873, 221891, 221909, 221941, 221951, 221953, 221957, 221987, 221989, 221999, 222007, 222011, 222023, 222029, 222041, 222043]

private theorem segment81_2_eq : primesIn 221847 222047 = segment81_2 := by decide +kernel

private def segment81_3 : List ℕ := [222059, 222067, 222073, 222107, 222109, 222113, 222127, 222137, 222149, 222151, 222161, 222163, 222193, 222197, 222199]

private theorem segment81_3_eq : primesIn 222047 222247 = segment81_3 := by decide +kernel

private def segment81_4 : List ℕ := [222247, 222269, 222289, 222293, 222311, 222317, 222323, 222329, 222337, 222347, 222349, 222361, 222367, 222379, 222389, 222403, 222419, 222437]

private theorem segment81_4_eq : primesIn 222247 222447 = segment81_4 := by decide +kernel

private def segment81_5 : List ℕ := [222461, 222493, 222499, 222511, 222527, 222533, 222553, 222557, 222587, 222601, 222613, 222619, 222643]

private theorem segment81_5_eq : primesIn 222447 222647 = segment81_5 := by decide +kernel

private def segment81_6 : List ℕ := [222647, 222659, 222679, 222707, 222713, 222731, 222773, 222779, 222787, 222791, 222793, 222799, 222823, 222839, 222841]

private theorem segment81_6_eq : primesIn 222647 222847 = segment81_6 := by decide +kernel

private def segment81_7 : List ℕ := [222857, 222863, 222877, 222883, 222913, 222919, 222931, 222941, 222947, 222953, 222967, 222977, 222979, 222991, 223007, 223009, 223019, 223037]

private theorem segment81_7_eq : primesIn 222847 223047 = segment81_7 := by decide +kernel

private def segment81_8 : List ℕ := [223049, 223051, 223061, 223063, 223087, 223099, 223103, 223129, 223133, 223151, 223207, 223211, 223217, 223219, 223229, 223241, 223243]

private theorem segment81_8_eq : primesIn 223047 223247 = segment81_8 := by decide +kernel

private def segment81_9 : List ℕ := [223247, 223253, 223259, 223273, 223277, 223283, 223291, 223303, 223313, 223319, 223331, 223337, 223339, 223361, 223367, 223381, 223403, 223423, 223429, 223439, 223441]

private theorem segment81_9_eq : primesIn 223247 223447 = segment81_9 := by decide +kernel

private def segment81_10 : List ℕ := [223463, 223469, 223481, 223493, 223507, 223529, 223543, 223547, 223549, 223577, 223589, 223621, 223633, 223637]

private theorem segment81_10_eq : primesIn 223447 223647 = segment81_10 := by decide +kernel

private def segment81_11 : List ℕ := [223667, 223679, 223681, 223697, 223711, 223747, 223753, 223757, 223759, 223781, 223823, 223829, 223831, 223837, 223841, 223843]

private theorem segment81_11_eq : primesIn 223647 223847 = segment81_11 := by decide +kernel

private def segment81_12 : List ℕ := [223849, 223903, 223919, 223921, 223939, 223963, 223969, 223999, 224011, 224027, 224033, 224041]

private theorem segment81_12_eq : primesIn 223847 224047 = segment81_12 := by decide +kernel

private def segment81_13 : List ℕ := [224047, 224057, 224069, 224071, 224101]

private theorem segment81_13_eq : primesIn 224047 224113 = segment81_13 := by decide +kernel

private def primes81_13 : List ℕ := segment81_13

private theorem primes81_13_eq : primesIn 224047 224113 = primes81_13 :=
  segment81_13_eq

private def primes81_12 : List ℕ := segment81_12 ++ primes81_13

private theorem primes81_12_eq : primesIn 223847 224113 = primes81_12 := by
  unfold primes81_12
  exact primesIn_join_checked (a := 223847) (b := 224047) (c := 224113)
    (xs := segment81_12) (ys := primes81_13) (by decide) (by decide)
    segment81_12_eq primes81_13_eq

private def primes81_11 : List ℕ := segment81_11 ++ primes81_12

private theorem primes81_11_eq : primesIn 223647 224113 = primes81_11 := by
  unfold primes81_11
  exact primesIn_join_checked (a := 223647) (b := 223847) (c := 224113)
    (xs := segment81_11) (ys := primes81_12) (by decide) (by decide)
    segment81_11_eq primes81_12_eq

private def primes81_10 : List ℕ := segment81_10 ++ primes81_11

private theorem primes81_10_eq : primesIn 223447 224113 = primes81_10 := by
  unfold primes81_10
  exact primesIn_join_checked (a := 223447) (b := 223647) (c := 224113)
    (xs := segment81_10) (ys := primes81_11) (by decide) (by decide)
    segment81_10_eq primes81_11_eq

private def primes81_9 : List ℕ := segment81_9 ++ primes81_10

private theorem primes81_9_eq : primesIn 223247 224113 = primes81_9 := by
  unfold primes81_9
  exact primesIn_join_checked (a := 223247) (b := 223447) (c := 224113)
    (xs := segment81_9) (ys := primes81_10) (by decide) (by decide)
    segment81_9_eq primes81_10_eq

private def primes81_8 : List ℕ := segment81_8 ++ primes81_9

private theorem primes81_8_eq : primesIn 223047 224113 = primes81_8 := by
  unfold primes81_8
  exact primesIn_join_checked (a := 223047) (b := 223247) (c := 224113)
    (xs := segment81_8) (ys := primes81_9) (by decide) (by decide)
    segment81_8_eq primes81_9_eq

private def primes81_7 : List ℕ := segment81_7 ++ primes81_8

private theorem primes81_7_eq : primesIn 222847 224113 = primes81_7 := by
  unfold primes81_7
  exact primesIn_join_checked (a := 222847) (b := 223047) (c := 224113)
    (xs := segment81_7) (ys := primes81_8) (by decide) (by decide)
    segment81_7_eq primes81_8_eq

private def primes81_6 : List ℕ := segment81_6 ++ primes81_7

private theorem primes81_6_eq : primesIn 222647 224113 = primes81_6 := by
  unfold primes81_6
  exact primesIn_join_checked (a := 222647) (b := 222847) (c := 224113)
    (xs := segment81_6) (ys := primes81_7) (by decide) (by decide)
    segment81_6_eq primes81_7_eq

private def primes81_5 : List ℕ := segment81_5 ++ primes81_6

private theorem primes81_5_eq : primesIn 222447 224113 = primes81_5 := by
  unfold primes81_5
  exact primesIn_join_checked (a := 222447) (b := 222647) (c := 224113)
    (xs := segment81_5) (ys := primes81_6) (by decide) (by decide)
    segment81_5_eq primes81_6_eq

private def primes81_4 : List ℕ := segment81_4 ++ primes81_5

private theorem primes81_4_eq : primesIn 222247 224113 = primes81_4 := by
  unfold primes81_4
  exact primesIn_join_checked (a := 222247) (b := 222447) (c := 224113)
    (xs := segment81_4) (ys := primes81_5) (by decide) (by decide)
    segment81_4_eq primes81_5_eq

private def primes81_3 : List ℕ := segment81_3 ++ primes81_4

private theorem primes81_3_eq : primesIn 222047 224113 = primes81_3 := by
  unfold primes81_3
  exact primesIn_join_checked (a := 222047) (b := 222247) (c := 224113)
    (xs := segment81_3) (ys := primes81_4) (by decide) (by decide)
    segment81_3_eq primes81_4_eq

private def primes81_2 : List ℕ := segment81_2 ++ primes81_3

private theorem primes81_2_eq : primesIn 221847 224113 = primes81_2 := by
  unfold primes81_2
  exact primesIn_join_checked (a := 221847) (b := 222047) (c := 224113)
    (xs := segment81_2) (ys := primes81_3) (by decide) (by decide)
    segment81_2_eq primes81_3_eq

private def primes81_1 : List ℕ := segment81_1 ++ primes81_2

private theorem primes81_1_eq : primesIn 221647 224113 = primes81_1 := by
  unfold primes81_1
  exact primesIn_join_checked (a := 221647) (b := 221847) (c := 224113)
    (xs := segment81_1) (ys := primes81_2) (by decide) (by decide)
    segment81_1_eq primes81_2_eq

private def primes81_0 : List ℕ := segment81_0 ++ primes81_1

private theorem primes81_0_eq : primesIn 221447 224113 = primes81_0 := by
  unfold primes81_0
  exact primesIn_join_checked (a := 221447) (b := 221647) (c := 224113)
    (xs := segment81_0) (ys := primes81_1) (by decide) (by decide)
    segment81_0_eq primes81_1_eq

private def lengths81 : List ℕ := [5, 2, 1, 3, 1, 2, 1, 2, 3, 2, 8, 1, 3, 2, 1, 1, 1, 1, 4, 5, 2, 2, 3, 3, 2, 4, 3, 1, 1, 2, 7, 2, 2, 1, 1, 1, 1, 2, 1, 2, 2, 1, 1, 2, 2, 1, 1, 2, 1, 6, 1, 2, 2, 2, 2, 4, 3, 1, 3, 1, 4, 1, 2, 2, 1, 5, 5, 4, 3, 3, 2, 1, 1, 4, 2, 1, 1, 1, 1, 3, 1, 1, 1, 2, 1, 2, 1, 1, 4, 1, 7, 1, 2, 1, 2, 1, 1, 5, 2, 1]

theorem clusterBlock81 :
    VerifiedClusterBlock ⟨7900, 221447, some 221413⟩ ⟨8000, 224113, some 224101⟩ := by
  refine ⟨primes81_0, lengths81, primes81_0_eq, ?_, by decide +kernel⟩
  exact (encodedLengths_eq 7900 100 (by decide) (by decide +kernel)).trans (by decide +kernel)

private def segment82_0 : List ℕ := [224113, 224129, 224131, 224149, 224153, 224171, 224177, 224197, 224201, 224209, 224221, 224233, 224239, 224251, 224261, 224267, 224291, 224299, 224303, 224309]

private theorem segment82_0_eq : primesIn 224113 224313 = segment82_0 := by decide +kernel

private def segment82_1 : List ℕ := [224317, 224327, 224351, 224359, 224363, 224401, 224423, 224429, 224443, 224449, 224461, 224467, 224473, 224491, 224501]

private theorem segment82_1_eq : primesIn 224313 224513 = segment82_1 := by decide +kernel

private def segment82_2 : List ℕ := [224513, 224527, 224563, 224569, 224579, 224591, 224603, 224611, 224617, 224629, 224633, 224669, 224677, 224683, 224699, 224711]

private theorem segment82_2_eq : primesIn 224513 224713 = segment82_2 := by decide +kernel

private def segment82_3 : List ℕ := [224717, 224729, 224737, 224743, 224759, 224771, 224797, 224813, 224831, 224863, 224869, 224881, 224891, 224897, 224909, 224911]

private theorem segment82_3_eq : primesIn 224713 224913 = segment82_3 := by decide +kernel

private def segment82_4 : List ℕ := [224921, 224929, 224947, 224951, 224969, 224977, 224993, 225023, 225037, 225061, 225067, 225077, 225079, 225089, 225109]

private theorem segment82_4_eq : primesIn 224913 225113 = segment82_4 := by decide +kernel

private def segment82_5 : List ℕ := [225119, 225133, 225143, 225149, 225157, 225161, 225163, 225167, 225217, 225221, 225223, 225227, 225241, 225257, 225263, 225287, 225289, 225299, 225307]

private theorem segment82_5_eq : primesIn 225113 225313 = segment82_5 := by decide +kernel

private def segment82_6 : List ℕ := [225341, 225343, 225347, 225349, 225353, 225371, 225373, 225383, 225427, 225431, 225457, 225461, 225479, 225493, 225499, 225503, 225509]

private theorem segment82_6_eq : primesIn 225313 225513 = segment82_6 := by decide +kernel

private def segment82_7 : List ℕ := [225523, 225527, 225529, 225569, 225581, 225583, 225601, 225611, 225613, 225619, 225629, 225637, 225671, 225683, 225689, 225697]

private theorem segment82_7_eq : primesIn 225513 225713 = segment82_7 := by decide +kernel

private def segment82_8 : List ℕ := [225721, 225733, 225749, 225751, 225767, 225769, 225779, 225781, 225809, 225821, 225829, 225839, 225859, 225871, 225889]

private theorem segment82_8_eq : primesIn 225713 225913 = segment82_8 := by decide +kernel

private def segment82_9 : List ℕ := [225919, 225931, 225941, 225943, 225949, 225961, 225977, 225983, 225989, 226001, 226007, 226013, 226027, 226063, 226087, 226099, 226103]

private theorem segment82_9_eq : primesIn 225913 226113 = segment82_9 := by decide +kernel

private def segment82_10 : List ℕ := [226123, 226129, 226133, 226141, 226169, 226183, 226189, 226199, 226201, 226217, 226231, 226241, 226267, 226283, 226307]

private theorem segment82_10_eq : primesIn 226113 226313 = segment82_10 := by decide +kernel

private def segment82_11 : List ℕ := [226313, 226337, 226357, 226367, 226379, 226381, 226397, 226409, 226427, 226433, 226451, 226453, 226463, 226483, 226487, 226511]

private theorem segment82_11_eq : primesIn 226313 226513 = segment82_11 := by decide +kernel

private def segment82_12 : List ℕ := [226531, 226547, 226549, 226553, 226571, 226601, 226609, 226621, 226631, 226637, 226643, 226649, 226657, 226663, 226669, 226691, 226697]

private theorem segment82_12_eq : primesIn 226513 226713 = segment82_12 := by decide +kernel

private def segment82_13 : List ℕ := [226741, 226753]

private theorem segment82_13_eq : primesIn 226713 226769 = segment82_13 := by decide +kernel

private def primes82_13 : List ℕ := segment82_13

private theorem primes82_13_eq : primesIn 226713 226769 = primes82_13 :=
  segment82_13_eq

private def primes82_12 : List ℕ := segment82_12 ++ primes82_13

private theorem primes82_12_eq : primesIn 226513 226769 = primes82_12 := by
  unfold primes82_12
  exact primesIn_join_checked (a := 226513) (b := 226713) (c := 226769)
    (xs := segment82_12) (ys := primes82_13) (by decide) (by decide)
    segment82_12_eq primes82_13_eq

private def primes82_11 : List ℕ := segment82_11 ++ primes82_12

private theorem primes82_11_eq : primesIn 226313 226769 = primes82_11 := by
  unfold primes82_11
  exact primesIn_join_checked (a := 226313) (b := 226513) (c := 226769)
    (xs := segment82_11) (ys := primes82_12) (by decide) (by decide)
    segment82_11_eq primes82_12_eq

private def primes82_10 : List ℕ := segment82_10 ++ primes82_11

private theorem primes82_10_eq : primesIn 226113 226769 = primes82_10 := by
  unfold primes82_10
  exact primesIn_join_checked (a := 226113) (b := 226313) (c := 226769)
    (xs := segment82_10) (ys := primes82_11) (by decide) (by decide)
    segment82_10_eq primes82_11_eq

private def primes82_9 : List ℕ := segment82_9 ++ primes82_10

private theorem primes82_9_eq : primesIn 225913 226769 = primes82_9 := by
  unfold primes82_9
  exact primesIn_join_checked (a := 225913) (b := 226113) (c := 226769)
    (xs := segment82_9) (ys := primes82_10) (by decide) (by decide)
    segment82_9_eq primes82_10_eq

private def primes82_8 : List ℕ := segment82_8 ++ primes82_9

private theorem primes82_8_eq : primesIn 225713 226769 = primes82_8 := by
  unfold primes82_8
  exact primesIn_join_checked (a := 225713) (b := 225913) (c := 226769)
    (xs := segment82_8) (ys := primes82_9) (by decide) (by decide)
    segment82_8_eq primes82_9_eq

private def primes82_7 : List ℕ := segment82_7 ++ primes82_8

private theorem primes82_7_eq : primesIn 225513 226769 = primes82_7 := by
  unfold primes82_7
  exact primesIn_join_checked (a := 225513) (b := 225713) (c := 226769)
    (xs := segment82_7) (ys := primes82_8) (by decide) (by decide)
    segment82_7_eq primes82_8_eq

private def primes82_6 : List ℕ := segment82_6 ++ primes82_7

private theorem primes82_6_eq : primesIn 225313 226769 = primes82_6 := by
  unfold primes82_6
  exact primesIn_join_checked (a := 225313) (b := 225513) (c := 226769)
    (xs := segment82_6) (ys := primes82_7) (by decide) (by decide)
    segment82_6_eq primes82_7_eq

private def primes82_5 : List ℕ := segment82_5 ++ primes82_6

private theorem primes82_5_eq : primesIn 225113 226769 = primes82_5 := by
  unfold primes82_5
  exact primesIn_join_checked (a := 225113) (b := 225313) (c := 226769)
    (xs := segment82_5) (ys := primes82_6) (by decide) (by decide)
    segment82_5_eq primes82_6_eq

private def primes82_4 : List ℕ := segment82_4 ++ primes82_5

private theorem primes82_4_eq : primesIn 224913 226769 = primes82_4 := by
  unfold primes82_4
  exact primesIn_join_checked (a := 224913) (b := 225113) (c := 226769)
    (xs := segment82_4) (ys := primes82_5) (by decide) (by decide)
    segment82_4_eq primes82_5_eq

private def primes82_3 : List ℕ := segment82_3 ++ primes82_4

private theorem primes82_3_eq : primesIn 224713 226769 = primes82_3 := by
  unfold primes82_3
  exact primesIn_join_checked (a := 224713) (b := 224913) (c := 226769)
    (xs := segment82_3) (ys := primes82_4) (by decide) (by decide)
    segment82_3_eq primes82_4_eq

private def primes82_2 : List ℕ := segment82_2 ++ primes82_3

private theorem primes82_2_eq : primesIn 224513 226769 = primes82_2 := by
  unfold primes82_2
  exact primesIn_join_checked (a := 224513) (b := 224713) (c := 226769)
    (xs := segment82_2) (ys := primes82_3) (by decide) (by decide)
    segment82_2_eq primes82_3_eq

private def primes82_1 : List ℕ := segment82_1 ++ primes82_2

private theorem primes82_1_eq : primesIn 224313 226769 = primes82_1 := by
  unfold primes82_1
  exact primesIn_join_checked (a := 224313) (b := 224513) (c := 226769)
    (xs := segment82_1) (ys := primes82_2) (by decide) (by decide)
    segment82_1_eq primes82_2_eq

private def primes82_0 : List ℕ := segment82_0 ++ primes82_1

private theorem primes82_0_eq : primesIn 224113 226769 = primes82_0 := by
  unfold primes82_0
  exact primesIn_join_checked (a := 224113) (b := 224313) (c := 226769)
    (xs := segment82_0) (ys := primes82_1) (by decide) (by decide)
    segment82_0_eq primes82_1_eq

private def lengths82 : List ℕ := [1, 2, 2, 2, 3, 1, 2, 3, 6, 3, 1, 2, 2, 3, 2, 1, 1, 3, 1, 3, 2, 3, 1, 2, 3, 1, 1, 1, 1, 1, 2, 3, 4, 2, 2, 1, 1, 1, 5, 2, 7, 4, 1, 2, 4, 5, 3, 2, 2, 1, 4, 3, 1, 2, 6, 1, 3, 1, 1, 2, 4, 1, 3, 1, 1, 1, 1, 4, 1, 3, 3, 1, 1, 1, 2, 4, 1, 4, 1, 2, 1, 1, 2, 1, 2, 2, 1, 1, 2, 3, 2, 1, 1, 3, 1, 2, 8, 2, 1, 1]

theorem clusterBlock82 :
    VerifiedClusterBlock ⟨8000, 224113, some 224101⟩ ⟨8100, 226769, some 226753⟩ := by
  refine ⟨primes82_0, lengths82, primes82_0_eq, ?_, by decide +kernel⟩
  exact (encodedLengths_eq 8000 100 (by decide) (by decide +kernel)).trans (by decide +kernel)

private def segment83_0 : List ℕ := [226769, 226777, 226783, 226789, 226799, 226813, 226817, 226819, 226823, 226843, 226871, 226901, 226903, 226907, 226913, 226937, 226943]

private theorem segment83_0_eq : primesIn 226769 226969 = segment83_0 := by decide +kernel

private def segment83_1 : List ℕ := [226991, 227011, 227027, 227053, 227081, 227089, 227093, 227111, 227113, 227131, 227147, 227153, 227159, 227167]

private theorem segment83_1_eq : primesIn 226969 227169 = segment83_1 := by decide +kernel

private def segment83_2 : List ℕ := [227177, 227189, 227191, 227207, 227219, 227231, 227233, 227251, 227257, 227267, 227281, 227299, 227303, 227363]

private theorem segment83_2_eq : primesIn 227169 227369 = segment83_2 := by decide +kernel

private def segment83_3 : List ℕ := [227371, 227377, 227387, 227393, 227399, 227407, 227419, 227431, 227453, 227459, 227467, 227471, 227473, 227489, 227497, 227501, 227519, 227531, 227533, 227537, 227561, 227567]

private theorem segment83_3_eq : primesIn 227369 227569 = segment83_3 := by decide +kernel

private def segment83_4 : List ℕ := [227569, 227581, 227593, 227597, 227603, 227609, 227611, 227627, 227629, 227651, 227653, 227663, 227671, 227693, 227699, 227707, 227719, 227729, 227743]

private theorem segment83_4_eq : primesIn 227569 227769 = segment83_4 := by decide +kernel

private def segment83_5 : List ℕ := [227789, 227797, 227827, 227849, 227869, 227873, 227893, 227947, 227951]

private theorem segment83_5_eq : primesIn 227769 227969 = segment83_5 := by decide +kernel

private def segment83_6 : List ℕ := [227977, 227989, 227993, 228013, 228023, 228049, 228061, 228077, 228097, 228103, 228113, 228127, 228131, 228139]

private theorem segment83_6_eq : primesIn 227969 228169 = segment83_6 := by decide +kernel

private def segment83_7 : List ℕ := [228181, 228197, 228199, 228203, 228211, 228223, 228233, 228251, 228257, 228281, 228299, 228301, 228307, 228311, 228331, 228337, 228341, 228353, 228359]

private theorem segment83_7_eq : primesIn 228169 228369 = segment83_7 := by decide +kernel

private def segment83_8 : List ℕ := [228383, 228409, 228419, 228421, 228427, 228443, 228451, 228457, 228461, 228469, 228479, 228509, 228511, 228517, 228521, 228523, 228539, 228559]

private theorem segment83_8_eq : primesIn 228369 228569 = segment83_8 := by decide +kernel

private def segment83_9 : List ℕ := [228577, 228581, 228587, 228593, 228601, 228611, 228617, 228619, 228637, 228647, 228677, 228707, 228713, 228731, 228733, 228737, 228751, 228757]

private theorem segment83_9_eq : primesIn 228569 228769 = segment83_9 := by decide +kernel

private def segment83_10 : List ℕ := [228773, 228793, 228797, 228799, 228829, 228841, 228847, 228853, 228859, 228869, 228881, 228883, 228887, 228901, 228911, 228913, 228923, 228929, 228953, 228959, 228961]

private theorem segment83_10_eq : primesIn 228769 228969 = segment83_10 := by decide +kernel

private def segment83_11 : List ℕ := [228983, 228989, 229003, 229027, 229037, 229081, 229093, 229123, 229127, 229133, 229139, 229153, 229157]

private theorem segment83_11_eq : primesIn 228969 229169 = segment83_11 := by decide +kernel

private def segment83_12 : List ℕ := [229171, 229181, 229189, 229199, 229213, 229217, 229223, 229237, 229247, 229249, 229253, 229261, 229267, 229283, 229309, 229321, 229343, 229351]

private theorem segment83_12_eq : primesIn 229169 229369 = segment83_12 := by decide +kernel

private def segment83_13 : List ℕ := [229373, 229393, 229399, 229403, 229409, 229423, 229433, 229459, 229469, 229487, 229499, 229507, 229519, 229529, 229547, 229549, 229553, 229561]

private theorem segment83_13_eq : primesIn 229369 229569 = segment83_13 := by decide +kernel

private def segment83_14 : List ℕ := [229583, 229589, 229591, 229601]

private theorem segment83_14_eq : primesIn 229569 229613 = segment83_14 := by decide +kernel

private def primes83_14 : List ℕ := segment83_14

private theorem primes83_14_eq : primesIn 229569 229613 = primes83_14 :=
  segment83_14_eq

private def primes83_13 : List ℕ := segment83_13 ++ primes83_14

private theorem primes83_13_eq : primesIn 229369 229613 = primes83_13 := by
  unfold primes83_13
  exact primesIn_join_checked (a := 229369) (b := 229569) (c := 229613)
    (xs := segment83_13) (ys := primes83_14) (by decide) (by decide)
    segment83_13_eq primes83_14_eq

private def primes83_12 : List ℕ := segment83_12 ++ primes83_13

private theorem primes83_12_eq : primesIn 229169 229613 = primes83_12 := by
  unfold primes83_12
  exact primesIn_join_checked (a := 229169) (b := 229369) (c := 229613)
    (xs := segment83_12) (ys := primes83_13) (by decide) (by decide)
    segment83_12_eq primes83_13_eq

private def primes83_11 : List ℕ := segment83_11 ++ primes83_12

private theorem primes83_11_eq : primesIn 228969 229613 = primes83_11 := by
  unfold primes83_11
  exact primesIn_join_checked (a := 228969) (b := 229169) (c := 229613)
    (xs := segment83_11) (ys := primes83_12) (by decide) (by decide)
    segment83_11_eq primes83_12_eq

private def primes83_10 : List ℕ := segment83_10 ++ primes83_11

private theorem primes83_10_eq : primesIn 228769 229613 = primes83_10 := by
  unfold primes83_10
  exact primesIn_join_checked (a := 228769) (b := 228969) (c := 229613)
    (xs := segment83_10) (ys := primes83_11) (by decide) (by decide)
    segment83_10_eq primes83_11_eq

private def primes83_9 : List ℕ := segment83_9 ++ primes83_10

private theorem primes83_9_eq : primesIn 228569 229613 = primes83_9 := by
  unfold primes83_9
  exact primesIn_join_checked (a := 228569) (b := 228769) (c := 229613)
    (xs := segment83_9) (ys := primes83_10) (by decide) (by decide)
    segment83_9_eq primes83_10_eq

private def primes83_8 : List ℕ := segment83_8 ++ primes83_9

private theorem primes83_8_eq : primesIn 228369 229613 = primes83_8 := by
  unfold primes83_8
  exact primesIn_join_checked (a := 228369) (b := 228569) (c := 229613)
    (xs := segment83_8) (ys := primes83_9) (by decide) (by decide)
    segment83_8_eq primes83_9_eq

private def primes83_7 : List ℕ := segment83_7 ++ primes83_8

private theorem primes83_7_eq : primesIn 228169 229613 = primes83_7 := by
  unfold primes83_7
  exact primesIn_join_checked (a := 228169) (b := 228369) (c := 229613)
    (xs := segment83_7) (ys := primes83_8) (by decide) (by decide)
    segment83_7_eq primes83_8_eq

private def primes83_6 : List ℕ := segment83_6 ++ primes83_7

private theorem primes83_6_eq : primesIn 227969 229613 = primes83_6 := by
  unfold primes83_6
  exact primesIn_join_checked (a := 227969) (b := 228169) (c := 229613)
    (xs := segment83_6) (ys := primes83_7) (by decide) (by decide)
    segment83_6_eq primes83_7_eq

private def primes83_5 : List ℕ := segment83_5 ++ primes83_6

private theorem primes83_5_eq : primesIn 227769 229613 = primes83_5 := by
  unfold primes83_5
  exact primesIn_join_checked (a := 227769) (b := 227969) (c := 229613)
    (xs := segment83_5) (ys := primes83_6) (by decide) (by decide)
    segment83_5_eq primes83_6_eq

private def primes83_4 : List ℕ := segment83_4 ++ primes83_5

private theorem primes83_4_eq : primesIn 227569 229613 = primes83_4 := by
  unfold primes83_4
  exact primesIn_join_checked (a := 227569) (b := 227769) (c := 229613)
    (xs := segment83_4) (ys := primes83_5) (by decide) (by decide)
    segment83_4_eq primes83_5_eq

private def primes83_3 : List ℕ := segment83_3 ++ primes83_4

private theorem primes83_3_eq : primesIn 227369 229613 = primes83_3 := by
  unfold primes83_3
  exact primesIn_join_checked (a := 227369) (b := 227569) (c := 229613)
    (xs := segment83_3) (ys := primes83_4) (by decide) (by decide)
    segment83_3_eq primes83_4_eq

private def primes83_2 : List ℕ := segment83_2 ++ primes83_3

private theorem primes83_2_eq : primesIn 227169 229613 = primes83_2 := by
  unfold primes83_2
  exact primesIn_join_checked (a := 227169) (b := 227369) (c := 229613)
    (xs := segment83_2) (ys := primes83_3) (by decide) (by decide)
    segment83_2_eq primes83_3_eq

private def primes83_1 : List ℕ := segment83_1 ++ primes83_2

private theorem primes83_1_eq : primesIn 226969 229613 = primes83_1 := by
  unfold primes83_1
  exact primesIn_join_checked (a := 226969) (b := 227169) (c := 229613)
    (xs := segment83_1) (ys := primes83_2) (by decide) (by decide)
    segment83_1_eq primes83_2_eq

private def primes83_0 : List ℕ := segment83_0 ++ primes83_1

private theorem primes83_0_eq : primesIn 226769 229613 = primes83_0 := by
  unfold primes83_0
  exact primesIn_join_checked (a := 226769) (b := 226969) (c := 229613)
    (xs := segment83_0) (ys := primes83_1) (by decide) (by decide)
    segment83_0_eq primes83_1_eq

private def lengths83 : List ℕ := [5, 4, 1, 1, 4, 2, 1, 1, 1, 1, 3, 2, 1, 5, 2, 1, 1, 2, 3, 1, 2, 7, 1, 1, 5, 3, 1, 3, 3, 1, 5, 2, 4, 3, 2, 1, 2, 1, 1, 2, 1, 2, 1, 2, 2, 1, 1, 1, 3, 3, 1, 4, 2, 2, 1, 4, 3, 2, 1, 4, 6, 5, 1, 1, 8, 2, 1, 2, 3, 2, 1, 3, 1, 5, 3, 5, 3, 2, 1, 2, 1, 1, 4, 2, 4, 3, 6, 1, 1, 1, 2, 1, 4, 2, 2, 1, 2, 2, 4, 4]

theorem clusterBlock83 :
    VerifiedClusterBlock ⟨8100, 226769, some 226753⟩ ⟨8200, 229613, some 229601⟩ := by
  refine ⟨primes83_0, lengths83, primes83_0_eq, ?_, by decide +kernel⟩
  exact (encodedLengths_eq 8100 100 (by decide) (by decide +kernel)).trans (by decide +kernel)

private def segment84_0 : List ℕ := [229613, 229627, 229631, 229637, 229639, 229681, 229693, 229699, 229703, 229711, 229717, 229727, 229739, 229751, 229753, 229759, 229763, 229769, 229771, 229777, 229781, 229799]

private theorem segment84_0_eq : primesIn 229613 229813 = segment84_0 := by decide +kernel

private def segment84_1 : List ℕ := [229813, 229819, 229837, 229841, 229847, 229849, 229897, 229903, 229937, 229939, 229949, 229961, 229963, 229979, 229981, 230003]

private theorem segment84_1_eq : primesIn 229813 230013 = segment84_1 := by decide +kernel

private def segment84_2 : List ℕ := [230017, 230047, 230059, 230063, 230077, 230081, 230089, 230101, 230107, 230117, 230123, 230137, 230143, 230149, 230189, 230203]

private theorem segment84_2_eq : primesIn 230013 230213 = segment84_2 := by decide +kernel

private def segment84_3 : List ℕ := [230213, 230221, 230227, 230233, 230239, 230257, 230273, 230281, 230291, 230303, 230309, 230311, 230327, 230339, 230341, 230353, 230357, 230369, 230383, 230387, 230389, 230393]

private theorem segment84_3_eq : primesIn 230213 230413 = segment84_3 := by decide +kernel

private def segment84_4 : List ℕ := [230431, 230449, 230453, 230467, 230471, 230479, 230501, 230507, 230539, 230551, 230561, 230563, 230567, 230597, 230611]

private theorem segment84_4_eq : primesIn 230413 230613 = segment84_4 := by decide +kernel

private def segment84_5 : List ℕ := [230647, 230653, 230663, 230683, 230693, 230719, 230729, 230743, 230761, 230767, 230771, 230773, 230779, 230807]

private theorem segment84_5_eq : primesIn 230613 230813 = segment84_5 := by decide +kernel

private def segment84_6 : List ℕ := [230819, 230827, 230833, 230849, 230861, 230863, 230873, 230891, 230929, 230933, 230939, 230941, 230959, 230969, 230977, 230999, 231001]

private theorem segment84_6_eq : primesIn 230813 231013 = segment84_6 := by decide +kernel

private def segment84_7 : List ℕ := [231017, 231019, 231031, 231041, 231053, 231067, 231079, 231107, 231109, 231131, 231169, 231197]

private theorem segment84_7_eq : primesIn 231013 231213 = segment84_7 := by decide +kernel

private def segment84_8 : List ℕ := [231223, 231241, 231269, 231271, 231277, 231289, 231293, 231299, 231317, 231323, 231331, 231347, 231349, 231359, 231367, 231379, 231409]

private theorem segment84_8_eq : primesIn 231213 231413 = segment84_8 := by decide +kernel

private def segment84_9 : List ℕ := [231419, 231431, 231433, 231443, 231461, 231463, 231479, 231481, 231493, 231503, 231529, 231533, 231547, 231551, 231559, 231563, 231571, 231589, 231599, 231607, 231611]

private theorem segment84_9_eq : primesIn 231413 231613 = segment84_9 := by decide +kernel

private def segment84_10 : List ℕ := [231613, 231631, 231643, 231661, 231677, 231701, 231709, 231719, 231779, 231799, 231809]

private theorem segment84_10_eq : primesIn 231613 231813 = segment84_10 := by decide +kernel

private def segment84_11 : List ℕ := [231821, 231823, 231827, 231839, 231841, 231859, 231871, 231877, 231893, 231901, 231919, 231923, 231943, 231947, 231961, 231967, 232003, 232007]

private theorem segment84_11_eq : primesIn 231813 232013 = segment84_11 := by decide +kernel

private def segment84_12 : List ℕ := [232013, 232049, 232051, 232073, 232079, 232081, 232091, 232103, 232109, 232117, 232129, 232153, 232171, 232187, 232189, 232207]

private theorem segment84_12_eq : primesIn 232013 232213 = segment84_12 := by decide +kernel

private def segment84_13 : List ℕ := [232217, 232259]

private theorem segment84_13_eq : primesIn 232213 232303 = segment84_13 := by decide +kernel

private def primes84_13 : List ℕ := segment84_13

private theorem primes84_13_eq : primesIn 232213 232303 = primes84_13 :=
  segment84_13_eq

private def primes84_12 : List ℕ := segment84_12 ++ primes84_13

private theorem primes84_12_eq : primesIn 232013 232303 = primes84_12 := by
  unfold primes84_12
  exact primesIn_join_checked (a := 232013) (b := 232213) (c := 232303)
    (xs := segment84_12) (ys := primes84_13) (by decide) (by decide)
    segment84_12_eq primes84_13_eq

private def primes84_11 : List ℕ := segment84_11 ++ primes84_12

private theorem primes84_11_eq : primesIn 231813 232303 = primes84_11 := by
  unfold primes84_11
  exact primesIn_join_checked (a := 231813) (b := 232013) (c := 232303)
    (xs := segment84_11) (ys := primes84_12) (by decide) (by decide)
    segment84_11_eq primes84_12_eq

private def primes84_10 : List ℕ := segment84_10 ++ primes84_11

private theorem primes84_10_eq : primesIn 231613 232303 = primes84_10 := by
  unfold primes84_10
  exact primesIn_join_checked (a := 231613) (b := 231813) (c := 232303)
    (xs := segment84_10) (ys := primes84_11) (by decide) (by decide)
    segment84_10_eq primes84_11_eq

private def primes84_9 : List ℕ := segment84_9 ++ primes84_10

private theorem primes84_9_eq : primesIn 231413 232303 = primes84_9 := by
  unfold primes84_9
  exact primesIn_join_checked (a := 231413) (b := 231613) (c := 232303)
    (xs := segment84_9) (ys := primes84_10) (by decide) (by decide)
    segment84_9_eq primes84_10_eq

private def primes84_8 : List ℕ := segment84_8 ++ primes84_9

private theorem primes84_8_eq : primesIn 231213 232303 = primes84_8 := by
  unfold primes84_8
  exact primesIn_join_checked (a := 231213) (b := 231413) (c := 232303)
    (xs := segment84_8) (ys := primes84_9) (by decide) (by decide)
    segment84_8_eq primes84_9_eq

private def primes84_7 : List ℕ := segment84_7 ++ primes84_8

private theorem primes84_7_eq : primesIn 231013 232303 = primes84_7 := by
  unfold primes84_7
  exact primesIn_join_checked (a := 231013) (b := 231213) (c := 232303)
    (xs := segment84_7) (ys := primes84_8) (by decide) (by decide)
    segment84_7_eq primes84_8_eq

private def primes84_6 : List ℕ := segment84_6 ++ primes84_7

private theorem primes84_6_eq : primesIn 230813 232303 = primes84_6 := by
  unfold primes84_6
  exact primesIn_join_checked (a := 230813) (b := 231013) (c := 232303)
    (xs := segment84_6) (ys := primes84_7) (by decide) (by decide)
    segment84_6_eq primes84_7_eq

private def primes84_5 : List ℕ := segment84_5 ++ primes84_6

private theorem primes84_5_eq : primesIn 230613 232303 = primes84_5 := by
  unfold primes84_5
  exact primesIn_join_checked (a := 230613) (b := 230813) (c := 232303)
    (xs := segment84_5) (ys := primes84_6) (by decide) (by decide)
    segment84_5_eq primes84_6_eq

private def primes84_4 : List ℕ := segment84_4 ++ primes84_5

private theorem primes84_4_eq : primesIn 230413 232303 = primes84_4 := by
  unfold primes84_4
  exact primesIn_join_checked (a := 230413) (b := 230613) (c := 232303)
    (xs := segment84_4) (ys := primes84_5) (by decide) (by decide)
    segment84_4_eq primes84_5_eq

private def primes84_3 : List ℕ := segment84_3 ++ primes84_4

private theorem primes84_3_eq : primesIn 230213 232303 = primes84_3 := by
  unfold primes84_3
  exact primesIn_join_checked (a := 230213) (b := 230413) (c := 232303)
    (xs := segment84_3) (ys := primes84_4) (by decide) (by decide)
    segment84_3_eq primes84_4_eq

private def primes84_2 : List ℕ := segment84_2 ++ primes84_3

private theorem primes84_2_eq : primesIn 230013 232303 = primes84_2 := by
  unfold primes84_2
  exact primesIn_join_checked (a := 230013) (b := 230213) (c := 232303)
    (xs := segment84_2) (ys := primes84_3) (by decide) (by decide)
    segment84_2_eq primes84_3_eq

private def primes84_1 : List ℕ := segment84_1 ++ primes84_2

private theorem primes84_1_eq : primesIn 229813 232303 = primes84_1 := by
  unfold primes84_1
  exact primesIn_join_checked (a := 229813) (b := 230013) (c := 232303)
    (xs := segment84_1) (ys := primes84_2) (by decide) (by decide)
    segment84_1_eq primes84_2_eq

private def primes84_0 : List ℕ := segment84_0 ++ primes84_1

private theorem primes84_0_eq : primesIn 229613 232303 = primes84_0 := by
  unfold primes84_0
  exact primesIn_join_checked (a := 229613) (b := 229813) (c := 232303)
    (xs := segment84_0) (ys := primes84_1) (by decide) (by decide)
    segment84_0_eq primes84_1_eq

private def lengths84 : List ℕ := [1, 4, 1, 6, 1, 8, 1, 2, 4, 2, 3, 2, 2, 1, 1, 1, 2, 3, 4, 3, 1, 6, 1, 3, 3, 1, 2, 2, 1, 4, 1, 2, 3, 2, 1, 4, 1, 1, 3, 2, 2, 1, 5, 1, 3, 1, 3, 1, 4, 3, 2, 2, 2, 1, 1, 1, 2, 1, 1, 1, 1, 1, 3, 3, 3, 4, 1, 2, 3, 2, 2, 2, 2, 5, 5, 1, 1, 1, 1, 3, 1, 2, 3, 2, 1, 2, 2, 2, 2, 2, 3, 2, 4, 3, 1, 1, 1, 2, 2, 1]

theorem clusterBlock84 :
    VerifiedClusterBlock ⟨8200, 229613, some 229601⟩ ⟨8300, 232303, some 232259⟩ := by
  refine ⟨primes84_0, lengths84, primes84_0_eq, ?_, by decide +kernel⟩
  exact (encodedLengths_eq 8200 100 (by decide) (by decide +kernel)).trans (by decide +kernel)
