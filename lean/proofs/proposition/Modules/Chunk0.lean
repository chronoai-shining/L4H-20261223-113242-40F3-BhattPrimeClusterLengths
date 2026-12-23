import Blocks

private def segment0_0 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199]

private theorem segment0_0_eq : primesIn 0 200 = segment0_0 := by decide +kernel

private def segment0_1 : List ℕ := [211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397]

private theorem segment0_1_eq : primesIn 200 400 = segment0_1 := by decide +kernel

private def segment0_2 : List ℕ := [401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599]

private theorem segment0_2_eq : primesIn 400 600 = segment0_2 := by decide +kernel

private def segment0_3 : List ℕ := [601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797]

private theorem segment0_3_eq : primesIn 600 800 = segment0_3 := by decide +kernel

private def segment0_4 : List ℕ := [809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997]

private theorem segment0_4_eq : primesIn 800 1000 = segment0_4 := by decide +kernel

private def segment0_5 : List ℕ := [1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193]

private theorem segment0_5_eq : primesIn 1000 1200 = segment0_5 := by decide +kernel

private def segment0_6 : List ℕ := [1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399]

private theorem segment0_6_eq : primesIn 1200 1400 = segment0_6 := by decide +kernel

private def segment0_7 : List ℕ := [1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597]

private theorem segment0_7_eq : primesIn 1400 1600 = segment0_7 := by decide +kernel

private def segment0_8 : List ℕ := [1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789]

private theorem segment0_8_eq : primesIn 1600 1800 = segment0_8 := by decide +kernel

private def segment0_9 : List ℕ := [1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999]

private theorem segment0_9_eq : primesIn 1800 2000 = segment0_9 := by decide +kernel

private def segment0_10 : List ℕ := [2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179]

private theorem segment0_10_eq : primesIn 2000 2200 = segment0_10 := by decide +kernel

private def segment0_11 : List ℕ := [2203, 2207, 2213, 2221]

private theorem segment0_11_eq : primesIn 2200 2237 = segment0_11 := by decide +kernel

private def primes0_11 : List ℕ := segment0_11

private theorem primes0_11_eq : primesIn 2200 2237 = primes0_11 :=
  segment0_11_eq

private def primes0_10 : List ℕ := segment0_10 ++ primes0_11

private theorem primes0_10_eq : primesIn 2000 2237 = primes0_10 := by
  unfold primes0_10
  exact primesIn_join_checked (a := 2000) (b := 2200) (c := 2237)
    (xs := segment0_10) (ys := primes0_11) (by decide) (by decide)
    segment0_10_eq primes0_11_eq

private def primes0_9 : List ℕ := segment0_9 ++ primes0_10

private theorem primes0_9_eq : primesIn 1800 2237 = primes0_9 := by
  unfold primes0_9
  exact primesIn_join_checked (a := 1800) (b := 2000) (c := 2237)
    (xs := segment0_9) (ys := primes0_10) (by decide) (by decide)
    segment0_9_eq primes0_10_eq

private def primes0_8 : List ℕ := segment0_8 ++ primes0_9

private theorem primes0_8_eq : primesIn 1600 2237 = primes0_8 := by
  unfold primes0_8
  exact primesIn_join_checked (a := 1600) (b := 1800) (c := 2237)
    (xs := segment0_8) (ys := primes0_9) (by decide) (by decide)
    segment0_8_eq primes0_9_eq

private def primes0_7 : List ℕ := segment0_7 ++ primes0_8

private theorem primes0_7_eq : primesIn 1400 2237 = primes0_7 := by
  unfold primes0_7
  exact primesIn_join_checked (a := 1400) (b := 1600) (c := 2237)
    (xs := segment0_7) (ys := primes0_8) (by decide) (by decide)
    segment0_7_eq primes0_8_eq

private def primes0_6 : List ℕ := segment0_6 ++ primes0_7

private theorem primes0_6_eq : primesIn 1200 2237 = primes0_6 := by
  unfold primes0_6
  exact primesIn_join_checked (a := 1200) (b := 1400) (c := 2237)
    (xs := segment0_6) (ys := primes0_7) (by decide) (by decide)
    segment0_6_eq primes0_7_eq

private def primes0_5 : List ℕ := segment0_5 ++ primes0_6

private theorem primes0_5_eq : primesIn 1000 2237 = primes0_5 := by
  unfold primes0_5
  exact primesIn_join_checked (a := 1000) (b := 1200) (c := 2237)
    (xs := segment0_5) (ys := primes0_6) (by decide) (by decide)
    segment0_5_eq primes0_6_eq

private def primes0_4 : List ℕ := segment0_4 ++ primes0_5

private theorem primes0_4_eq : primesIn 800 2237 = primes0_4 := by
  unfold primes0_4
  exact primesIn_join_checked (a := 800) (b := 1000) (c := 2237)
    (xs := segment0_4) (ys := primes0_5) (by decide) (by decide)
    segment0_4_eq primes0_5_eq

private def primes0_3 : List ℕ := segment0_3 ++ primes0_4

private theorem primes0_3_eq : primesIn 600 2237 = primes0_3 := by
  unfold primes0_3
  exact primesIn_join_checked (a := 600) (b := 800) (c := 2237)
    (xs := segment0_3) (ys := primes0_4) (by decide) (by decide)
    segment0_3_eq primes0_4_eq

private def primes0_2 : List ℕ := segment0_2 ++ primes0_3

private theorem primes0_2_eq : primesIn 400 2237 = primes0_2 := by
  unfold primes0_2
  exact primesIn_join_checked (a := 400) (b := 600) (c := 2237)
    (xs := segment0_2) (ys := primes0_3) (by decide) (by decide)
    segment0_2_eq primes0_3_eq

private def primes0_1 : List ℕ := segment0_1 ++ primes0_2

private theorem primes0_1_eq : primesIn 200 2237 = primes0_1 := by
  unfold primes0_1
  exact primesIn_join_checked (a := 200) (b := 400) (c := 2237)
    (xs := segment0_1) (ys := primes0_2) (by decide) (by decide)
    segment0_1_eq primes0_2_eq

private def primes0_0 : List ℕ := segment0_0 ++ primes0_1

private theorem primes0_0_eq : primesIn 0 2237 = primes0_0 := by
  unfold primes0_0
  exact primesIn_join_checked (a := 0) (b := 200) (c := 2237)
    (xs := segment0_0) (ys := primes0_1) (by decide) (by decide)
    segment0_0_eq primes0_1_eq

private def lengths0 : List ℕ := [30, 16, 1, 15, 4, 25, 6, 2, 15, 7, 16, 2, 7, 4, 4, 8, 6, 12, 9, 8, 6, 2, 9, 3, 4, 2, 9, 7, 1, 2, 8, 9, 4, 4, 7, 4, 2, 2, 1, 7, 3, 2, 2, 12, 3, 5, 2, 7, 1, 4]

theorem clusterBlock0 :
    VerifiedClusterBlock ⟨0, 0, none⟩ ⟨50, 2237, some 2221⟩ := by
  refine ⟨primes0_0, lengths0, primes0_0_eq, ?_, by decide +kernel⟩
  exact (encodedLengths_eq 0 50 (by decide) (by decide +kernel)).trans (by decide +kernel)

private def segment1_0 : List ℕ := [2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423]

private theorem segment1_0_eq : primesIn 2237 2437 = segment1_0 := by decide +kernel

private def segment1_1 : List ℕ := [2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633]

private theorem segment1_1_eq : primesIn 2437 2637 = segment1_1 := by decide +kernel

private def segment1_2 : List ℕ := [2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833]

private theorem segment1_2_eq : primesIn 2637 2837 = segment1_2 := by decide +kernel

private def segment1_3 : List ℕ := [2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023]

private theorem segment1_3_eq : primesIn 2837 3037 = segment1_3 := by decide +kernel

private def segment1_4 : List ℕ := [3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229]

private theorem segment1_4_eq : primesIn 3037 3237 = segment1_4 := by decide +kernel

private def segment1_5 : List ℕ := [3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413, 3433]

private theorem segment1_5_eq : primesIn 3237 3437 = segment1_5 := by decide +kernel

private def segment1_6 : List ℕ := [3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631]

private theorem segment1_6_eq : primesIn 3437 3637 = segment1_6 := by decide +kernel

private def segment1_7 : List ℕ := [3637, 3643, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739, 3761, 3767, 3769, 3779, 3793, 3797, 3803, 3821, 3823, 3833]

private theorem segment1_7_eq : primesIn 3637 3837 = segment1_7 := by decide +kernel

private def segment1_8 : List ℕ := []

private theorem segment1_8_eq : primesIn 3837 3847 = segment1_8 := by decide +kernel

private def primes1_8 : List ℕ := segment1_8

private theorem primes1_8_eq : primesIn 3837 3847 = primes1_8 :=
  segment1_8_eq

private def primes1_7 : List ℕ := segment1_7 ++ primes1_8

private theorem primes1_7_eq : primesIn 3637 3847 = primes1_7 := by
  unfold primes1_7
  exact primesIn_join_checked (a := 3637) (b := 3837) (c := 3847)
    (xs := segment1_7) (ys := primes1_8) (by decide) (by decide)
    segment1_7_eq primes1_8_eq

private def primes1_6 : List ℕ := segment1_6 ++ primes1_7

private theorem primes1_6_eq : primesIn 3437 3847 = primes1_6 := by
  unfold primes1_6
  exact primesIn_join_checked (a := 3437) (b := 3637) (c := 3847)
    (xs := segment1_6) (ys := primes1_7) (by decide) (by decide)
    segment1_6_eq primes1_7_eq

private def primes1_5 : List ℕ := segment1_5 ++ primes1_6

private theorem primes1_5_eq : primesIn 3237 3847 = primes1_5 := by
  unfold primes1_5
  exact primesIn_join_checked (a := 3237) (b := 3437) (c := 3847)
    (xs := segment1_5) (ys := primes1_6) (by decide) (by decide)
    segment1_5_eq primes1_6_eq

private def primes1_4 : List ℕ := segment1_4 ++ primes1_5

private theorem primes1_4_eq : primesIn 3037 3847 = primes1_4 := by
  unfold primes1_4
  exact primesIn_join_checked (a := 3037) (b := 3237) (c := 3847)
    (xs := segment1_4) (ys := primes1_5) (by decide) (by decide)
    segment1_4_eq primes1_5_eq

private def primes1_3 : List ℕ := segment1_3 ++ primes1_4

private theorem primes1_3_eq : primesIn 2837 3847 = primes1_3 := by
  unfold primes1_3
  exact primesIn_join_checked (a := 2837) (b := 3037) (c := 3847)
    (xs := segment1_3) (ys := primes1_4) (by decide) (by decide)
    segment1_3_eq primes1_4_eq

private def primes1_2 : List ℕ := segment1_2 ++ primes1_3

private theorem primes1_2_eq : primesIn 2637 3847 = primes1_2 := by
  unfold primes1_2
  exact primesIn_join_checked (a := 2637) (b := 2837) (c := 3847)
    (xs := segment1_2) (ys := primes1_3) (by decide) (by decide)
    segment1_2_eq primes1_3_eq

private def primes1_1 : List ℕ := segment1_1 ++ primes1_2

private theorem primes1_1_eq : primesIn 2437 3847 = primes1_1 := by
  unfold primes1_1
  exact primesIn_join_checked (a := 2437) (b := 2637) (c := 3847)
    (xs := segment1_1) (ys := primes1_2) (by decide) (by decide)
    segment1_1_eq primes1_2_eq

private def primes1_0 : List ℕ := segment1_0 ++ primes1_1

private theorem primes1_0_eq : primesIn 2237 3847 = primes1_0 := by
  unfold primes1_0
  exact primesIn_join_checked (a := 2237) (b := 2437) (c := 3847)
    (xs := segment1_0) (ys := primes1_1) (by decide) (by decide)
    segment1_0_eq primes1_1_eq

private def lengths1 : List ℕ := [4, 7, 2, 6, 7, 3, 3, 4, 1, 7, 1, 2, 3, 1, 20, 2, 5, 1, 6, 7, 1, 5, 5, 3, 2, 3, 3, 1, 3, 3, 5, 4, 1, 8, 2, 4, 2, 2, 1, 6, 2, 10, 4, 7, 1, 3, 8, 4, 3, 3]

theorem clusterBlock1 :
    VerifiedClusterBlock ⟨50, 2237, some 2221⟩ ⟨100, 3847, some 3833⟩ := by
  refine ⟨primes1_0, lengths1, primes1_0_eq, ?_, by decide +kernel⟩
  exact (encodedLengths_eq 50 50 (by decide) (by decide +kernel)).trans (by decide +kernel)

private def segment2_0 : List ℕ := [3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013, 4019, 4021, 4027]

private theorem segment2_0_eq : primesIn 3847 4047 = segment2_0 := by decide +kernel

private def segment2_1 : List ℕ := [4049, 4051, 4057, 4073, 4079, 4091, 4093, 4099, 4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231, 4241, 4243]

private theorem segment2_1_eq : primesIn 4047 4247 = segment2_1 := by decide +kernel

private def segment2_2 : List ℕ := [4253, 4259, 4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4397, 4409, 4421, 4423, 4441]

private theorem segment2_2_eq : primesIn 4247 4447 = segment2_2 := by decide +kernel

private def segment2_3 : List ℕ := [4447, 4451, 4457, 4463, 4481, 4483, 4493, 4507, 4513, 4517, 4519, 4523, 4547, 4549, 4561, 4567, 4583, 4591, 4597, 4603, 4621, 4637, 4639, 4643]

private theorem segment2_3_eq : primesIn 4447 4647 = segment2_3 := by decide +kernel

private def segment2_4 : List ℕ := [4649, 4651, 4657, 4663, 4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817, 4831]

private theorem segment2_4_eq : primesIn 4647 4847 = segment2_4 := by decide +kernel

private def segment2_5 : List ℕ := [4861, 4871, 4877, 4889, 4903, 4909, 4919, 4931, 4933, 4937, 4943, 4951, 4957, 4967, 4969, 4973, 4987, 4993, 4999, 5003, 5009, 5011, 5021, 5023, 5039]

private theorem segment2_5_eq : primesIn 4847 5047 = segment2_5 := by decide +kernel

private def segment2_6 : List ℕ := [5051, 5059, 5077, 5081, 5087, 5099, 5101, 5107, 5113, 5119, 5147, 5153, 5167, 5171, 5179, 5189, 5197, 5209, 5227, 5231, 5233, 5237]

private theorem segment2_6_eq : primesIn 5047 5247 = segment2_6 := by decide +kernel

private def segment2_7 : List ℕ := [5261, 5273, 5279, 5281, 5297, 5303, 5309]

private theorem segment2_7_eq : primesIn 5247 5323 = segment2_7 := by decide +kernel

private def primes2_7 : List ℕ := segment2_7

private theorem primes2_7_eq : primesIn 5247 5323 = primes2_7 :=
  segment2_7_eq

private def primes2_6 : List ℕ := segment2_6 ++ primes2_7

private theorem primes2_6_eq : primesIn 5047 5323 = primes2_6 := by
  unfold primes2_6
  exact primesIn_join_checked (a := 5047) (b := 5247) (c := 5323)
    (xs := segment2_6) (ys := primes2_7) (by decide) (by decide)
    segment2_6_eq primes2_7_eq

private def primes2_5 : List ℕ := segment2_5 ++ primes2_6

private theorem primes2_5_eq : primesIn 4847 5323 = primes2_5 := by
  unfold primes2_5
  exact primesIn_join_checked (a := 4847) (b := 5047) (c := 5323)
    (xs := segment2_5) (ys := primes2_6) (by decide) (by decide)
    segment2_5_eq primes2_6_eq

private def primes2_4 : List ℕ := segment2_4 ++ primes2_5

private theorem primes2_4_eq : primesIn 4647 5323 = primes2_4 := by
  unfold primes2_4
  exact primesIn_join_checked (a := 4647) (b := 4847) (c := 5323)
    (xs := segment2_4) (ys := primes2_5) (by decide) (by decide)
    segment2_4_eq primes2_5_eq

private def primes2_3 : List ℕ := segment2_3 ++ primes2_4

private theorem primes2_3_eq : primesIn 4447 5323 = primes2_3 := by
  unfold primes2_3
  exact primesIn_join_checked (a := 4447) (b := 4647) (c := 5323)
    (xs := segment2_3) (ys := primes2_4) (by decide) (by decide)
    segment2_3_eq primes2_4_eq

private def primes2_2 : List ℕ := segment2_2 ++ primes2_3

private theorem primes2_2_eq : primesIn 4247 5323 = primes2_2 := by
  unfold primes2_2
  exact primesIn_join_checked (a := 4247) (b := 4447) (c := 5323)
    (xs := segment2_2) (ys := primes2_3) (by decide) (by decide)
    segment2_2_eq primes2_3_eq

private def primes2_1 : List ℕ := segment2_1 ++ primes2_2

private theorem primes2_1_eq : primesIn 4047 5323 = primes2_1 := by
  unfold primes2_1
  exact primesIn_join_checked (a := 4047) (b := 4247) (c := 5323)
    (xs := segment2_1) (ys := primes2_2) (by decide) (by decide)
    segment2_1_eq primes2_2_eq

private def primes2_0 : List ℕ := segment2_0 ++ primes2_1

private theorem primes2_0_eq : primesIn 3847 5323 = primes2_0 := by
  unfold primes2_0
  exact primesIn_join_checked (a := 3847) (b := 4047) (c := 5323)
    (xs := segment2_0) (ys := primes2_1) (by decide) (by decide)
    segment2_0_eq primes2_1_eq

private def lengths2 : List ℕ := [4, 3, 7, 2, 1, 1, 7, 3, 2, 3, 1, 4, 3, 1, 16, 7, 2, 1, 2, 5, 3, 5, 2, 2, 4, 1, 9, 1, 1, 4, 2, 6, 2, 1, 3, 1, 3, 9, 8, 1, 2, 3, 5, 2, 5, 1, 4, 1, 3, 3]

theorem clusterBlock2 :
    VerifiedClusterBlock ⟨100, 3847, some 3833⟩ ⟨150, 5323, some 5309⟩ := by
  refine ⟨primes2_0, lengths2, primes2_0_eq, ?_, by decide +kernel⟩
  exact (encodedLengths_eq 100 50 (by decide) (by decide +kernel)).trans (by decide +kernel)

private def segment3_0 : List ℕ := [5323, 5333, 5347, 5351, 5381, 5387, 5393, 5399, 5407, 5413, 5417, 5419, 5431, 5437, 5441, 5443, 5449, 5471, 5477, 5479, 5483, 5501, 5503, 5507, 5519, 5521]

private theorem segment3_0_eq : primesIn 5323 5523 = segment3_0 := by decide +kernel

private def segment3_1 : List ℕ := [5527, 5531, 5557, 5563, 5569, 5573, 5581, 5591, 5623, 5639, 5641, 5647, 5651, 5653, 5657, 5659, 5669, 5683, 5689, 5693, 5701, 5711, 5717]

private theorem segment3_1_eq : primesIn 5523 5723 = segment3_1 := by decide +kernel

private def segment3_2 : List ℕ := [5737, 5741, 5743, 5749, 5779, 5783, 5791, 5801, 5807, 5813, 5821, 5827, 5839, 5843, 5849, 5851, 5857, 5861, 5867, 5869, 5879, 5881, 5897, 5903]

private theorem segment3_2_eq : primesIn 5723 5923 = segment3_2 := by decide +kernel

private def segment3_3 : List ℕ := [5923, 5927, 5939, 5953, 5981, 5987, 6007, 6011, 6029, 6037, 6043, 6047, 6053, 6067, 6073, 6079, 6089, 6091, 6101, 6113, 6121]

private theorem segment3_3_eq : primesIn 5923 6123 = segment3_3 := by decide +kernel

private def segment3_4 : List ℕ := [6131, 6133, 6143, 6151, 6163, 6173, 6197, 6199, 6203, 6211, 6217, 6221, 6229, 6247, 6257, 6263, 6269, 6271, 6277, 6287, 6299, 6301, 6311, 6317]

private theorem segment3_4_eq : primesIn 6123 6323 = segment3_4 := by decide +kernel

private def segment3_5 : List ℕ := [6323, 6329, 6337, 6343, 6353, 6359, 6361, 6367, 6373, 6379, 6389, 6397, 6421, 6427, 6449, 6451, 6469, 6473, 6481, 6491, 6521]

private theorem segment3_5_eq : primesIn 6323 6523 = segment3_5 := by decide +kernel

private def segment3_6 : List ℕ := [6529, 6547, 6551, 6553, 6563, 6569, 6571, 6577, 6581, 6599, 6607, 6619, 6637, 6653, 6659, 6661, 6673, 6679, 6689, 6691, 6701, 6703, 6709, 6719]

private theorem segment3_6_eq : primesIn 6523 6723 = segment3_6 := by decide +kernel

private def segment3_7 : List ℕ := [6733, 6737, 6761, 6763, 6779, 6781, 6791, 6793, 6803, 6823, 6827, 6829, 6833, 6841, 6857, 6863, 6869, 6871, 6883, 6899, 6907, 6911, 6917]

private theorem segment3_7_eq : primesIn 6723 6923 = segment3_7 := by decide +kernel

private def segment3_8 : List ℕ := [6947, 6949, 6959, 6961, 6967, 6971, 6977, 6983, 6991, 6997, 7001, 7013, 7019, 7027, 7039, 7043, 7057, 7069, 7079, 7103, 7109]

private theorem segment3_8_eq : primesIn 6923 7121 = segment3_8 := by decide +kernel

private def primes3_8 : List ℕ := segment3_8

private theorem primes3_8_eq : primesIn 6923 7121 = primes3_8 :=
  segment3_8_eq

private def primes3_7 : List ℕ := segment3_7 ++ primes3_8

private theorem primes3_7_eq : primesIn 6723 7121 = primes3_7 := by
  unfold primes3_7
  exact primesIn_join_checked (a := 6723) (b := 6923) (c := 7121)
    (xs := segment3_7) (ys := primes3_8) (by decide) (by decide)
    segment3_7_eq primes3_8_eq

private def primes3_6 : List ℕ := segment3_6 ++ primes3_7

private theorem primes3_6_eq : primesIn 6523 7121 = primes3_6 := by
  unfold primes3_6
  exact primesIn_join_checked (a := 6523) (b := 6723) (c := 7121)
    (xs := segment3_6) (ys := primes3_7) (by decide) (by decide)
    segment3_6_eq primes3_7_eq

private def primes3_5 : List ℕ := segment3_5 ++ primes3_6

private theorem primes3_5_eq : primesIn 6323 7121 = primes3_5 := by
  unfold primes3_5
  exact primesIn_join_checked (a := 6323) (b := 6523) (c := 7121)
    (xs := segment3_5) (ys := primes3_6) (by decide) (by decide)
    segment3_5_eq primes3_6_eq

private def primes3_4 : List ℕ := segment3_4 ++ primes3_5

private theorem primes3_4_eq : primesIn 6123 7121 = primes3_4 := by
  unfold primes3_4
  exact primesIn_join_checked (a := 6123) (b := 6323) (c := 7121)
    (xs := segment3_4) (ys := primes3_5) (by decide) (by decide)
    segment3_4_eq primes3_5_eq

private def primes3_3 : List ℕ := segment3_3 ++ primes3_4

private theorem primes3_3_eq : primesIn 5923 7121 = primes3_3 := by
  unfold primes3_3
  exact primesIn_join_checked (a := 5923) (b := 6123) (c := 7121)
    (xs := segment3_3) (ys := primes3_4) (by decide) (by decide)
    segment3_3_eq primes3_4_eq

private def primes3_2 : List ℕ := segment3_2 ++ primes3_3

private theorem primes3_2_eq : primesIn 5723 7121 = primes3_2 := by
  unfold primes3_2
  exact primesIn_join_checked (a := 5723) (b := 5923) (c := 7121)
    (xs := segment3_2) (ys := primes3_3) (by decide) (by decide)
    segment3_2_eq primes3_3_eq

private def primes3_1 : List ℕ := segment3_1 ++ primes3_2

private theorem primes3_1_eq : primesIn 5523 7121 = primes3_1 := by
  unfold primes3_1
  exact primesIn_join_checked (a := 5523) (b := 5723) (c := 7121)
    (xs := segment3_1) (ys := primes3_2) (by decide) (by decide)
    segment3_1_eq primes3_2_eq

private def primes3_0 : List ℕ := segment3_0 ++ primes3_1

private theorem primes3_0_eq : primesIn 5323 7121 = primes3_0 := by
  unfold primes3_0
  exact primesIn_join_checked (a := 5323) (b := 5523) (c := 7121)
    (xs := segment3_0) (ys := primes3_1) (by decide) (by decide)
    segment3_0_eq primes3_1_eq

private def lengths3 : List ℕ := [2, 2, 8, 5, 4, 3, 4, 6, 1, 8, 6, 4, 8, 10, 2, 2, 1, 1, 2, 2, 5, 6, 6, 2, 7, 7, 16, 2, 2, 4, 2, 8, 2, 1, 1, 3, 8, 2, 2, 5, 5, 4, 1, 4, 11, 3, 2, 1, 2, 2]

theorem clusterBlock3 :
    VerifiedClusterBlock ⟨150, 5323, some 5309⟩ ⟨200, 7121, some 7109⟩ := by
  refine ⟨primes3_0, lengths3, primes3_0_eq, ?_, by decide +kernel⟩
  exact (encodedLengths_eq 150 50 (by decide) (by decide +kernel)).trans (by decide +kernel)

private def segment4_0 : List ℕ := [7121, 7127, 7129, 7151, 7159, 7177, 7187, 7193, 7207, 7211, 7213, 7219, 7229, 7237, 7243, 7247, 7253, 7283, 7297, 7307, 7309]

private theorem segment4_0_eq : primesIn 7121 7321 = segment4_0 := by decide +kernel

private def segment4_1 : List ℕ := [7321, 7331, 7333, 7349, 7351, 7369, 7393, 7411, 7417, 7433, 7451, 7457, 7459, 7477, 7481, 7487, 7489, 7499, 7507, 7517]

private theorem segment4_1_eq : primesIn 7321 7521 = segment4_1 := by decide +kernel

private def segment4_2 : List ℕ := [7523, 7529, 7537, 7541, 7547, 7549, 7559, 7561, 7573, 7577, 7583, 7589, 7591, 7603, 7607, 7621, 7639, 7643, 7649, 7669, 7673, 7681, 7687, 7691, 7699, 7703, 7717]

private theorem segment4_2_eq : primesIn 7521 7721 = segment4_2 := by decide +kernel

private def segment4_3 : List ℕ := [7723, 7727, 7741, 7753, 7757, 7759, 7789, 7793, 7817, 7823, 7829, 7841, 7853, 7867, 7873, 7877, 7879, 7883, 7901, 7907, 7919]

private theorem segment4_3_eq : primesIn 7721 7921 = segment4_3 := by decide +kernel

private def segment4_4 : List ℕ := [7927, 7933, 7937, 7949, 7951, 7963, 7993, 8009, 8011, 8017, 8039, 8053, 8059, 8069, 8081, 8087, 8089, 8093, 8101, 8111, 8117]

private theorem segment4_4_eq : primesIn 7921 8121 = segment4_4 := by decide +kernel

private def segment4_5 : List ℕ := [8123, 8147, 8161, 8167, 8171, 8179, 8191, 8209, 8219, 8221, 8231, 8233, 8237, 8243, 8263, 8269, 8273, 8287, 8291, 8293, 8297, 8311, 8317]

private theorem segment4_5_eq : primesIn 8121 8321 = segment4_5 := by decide +kernel

private def segment4_6 : List ℕ := [8329, 8353, 8363, 8369, 8377, 8387, 8389, 8419, 8423, 8429, 8431, 8443, 8447, 8461, 8467, 8501, 8513]

private theorem segment4_6_eq : primesIn 8321 8521 = segment4_6 := by decide +kernel

private def segment4_7 : List ℕ := [8521, 8527, 8537, 8539, 8543, 8563, 8573, 8581, 8597, 8599, 8609, 8623, 8627, 8629, 8641, 8647, 8663, 8669, 8677, 8681, 8689, 8693, 8699, 8707, 8713, 8719]

private theorem segment4_7_eq : primesIn 8521 8721 = segment4_7 := by decide +kernel

private def segment4_8 : List ℕ := [8731, 8737, 8741, 8747, 8753, 8761, 8779, 8783, 8803, 8807, 8819, 8821, 8831, 8837, 8839, 8849, 8861, 8863, 8867, 8887, 8893]

private theorem segment4_8_eq : primesIn 8721 8921 = segment4_8 := by decide +kernel

private def segment4_9 : List ℕ := [8923, 8929, 8933, 8941, 8951, 8963, 8969, 8971, 8999, 9001, 9007, 9011, 9013, 9029, 9041, 9043, 9049, 9059, 9067, 9091, 9103, 9109]

private theorem segment4_9_eq : primesIn 8921 9121 = segment4_9 := by decide +kernel

private def segment4_10 : List ℕ := [9127, 9133, 9137, 9151, 9157, 9161, 9173, 9181, 9187, 9199, 9203, 9209, 9221, 9227, 9239, 9241, 9257, 9277, 9281, 9283, 9293, 9311, 9319]

private theorem segment4_10_eq : primesIn 9121 9321 = segment4_10 := by decide +kernel

private def segment4_11 : List ℕ := [9323, 9337, 9341, 9343, 9349, 9371, 9377, 9391, 9397, 9403, 9413, 9419, 9421, 9431, 9433, 9437, 9439, 9461, 9463, 9467, 9473, 9479, 9491, 9497, 9511]

private theorem segment4_11_eq : primesIn 9321 9521 = segment4_11 := by decide +kernel

private def segment4_12 : List ℕ := [9521, 9533, 9539, 9547, 9551, 9587, 9601, 9613, 9619, 9623, 9629, 9631, 9643, 9649, 9661, 9677, 9679, 9689, 9697, 9719]

private theorem segment4_12_eq : primesIn 9521 9721 = segment4_12 := by decide +kernel

private def segment4_13 : List ℕ := [9721, 9733, 9739, 9743, 9749, 9767, 9769, 9781, 9787, 9791, 9803, 9811, 9817, 9829, 9833, 9839, 9851, 9857, 9859, 9871, 9883, 9887, 9901, 9907]

private theorem segment4_13_eq : primesIn 9721 9921 = segment4_13 := by decide +kernel

private def segment4_14 : List ℕ := []

private theorem segment4_14_eq : primesIn 9921 9923 = segment4_14 := by decide +kernel

private def primes4_14 : List ℕ := segment4_14

private theorem primes4_14_eq : primesIn 9921 9923 = primes4_14 :=
  segment4_14_eq

private def primes4_13 : List ℕ := segment4_13 ++ primes4_14

private theorem primes4_13_eq : primesIn 9721 9923 = primes4_13 := by
  unfold primes4_13
  exact primesIn_join_checked (a := 9721) (b := 9921) (c := 9923)
    (xs := segment4_13) (ys := primes4_14) (by decide) (by decide)
    segment4_13_eq primes4_14_eq

private def primes4_12 : List ℕ := segment4_12 ++ primes4_13

private theorem primes4_12_eq : primesIn 9521 9923 = primes4_12 := by
  unfold primes4_12
  exact primesIn_join_checked (a := 9521) (b := 9721) (c := 9923)
    (xs := segment4_12) (ys := primes4_13) (by decide) (by decide)
    segment4_12_eq primes4_13_eq

private def primes4_11 : List ℕ := segment4_11 ++ primes4_12

private theorem primes4_11_eq : primesIn 9321 9923 = primes4_11 := by
  unfold primes4_11
  exact primesIn_join_checked (a := 9321) (b := 9521) (c := 9923)
    (xs := segment4_11) (ys := primes4_12) (by decide) (by decide)
    segment4_11_eq primes4_12_eq

private def primes4_10 : List ℕ := segment4_10 ++ primes4_11

private theorem primes4_10_eq : primesIn 9121 9923 = primes4_10 := by
  unfold primes4_10
  exact primesIn_join_checked (a := 9121) (b := 9321) (c := 9923)
    (xs := segment4_10) (ys := primes4_11) (by decide) (by decide)
    segment4_10_eq primes4_11_eq

private def primes4_9 : List ℕ := segment4_9 ++ primes4_10

private theorem primes4_9_eq : primesIn 8921 9923 = primes4_9 := by
  unfold primes4_9
  exact primesIn_join_checked (a := 8921) (b := 9121) (c := 9923)
    (xs := segment4_9) (ys := primes4_10) (by decide) (by decide)
    segment4_9_eq primes4_10_eq

private def primes4_8 : List ℕ := segment4_8 ++ primes4_9

private theorem primes4_8_eq : primesIn 8721 9923 = primes4_8 := by
  unfold primes4_8
  exact primesIn_join_checked (a := 8721) (b := 8921) (c := 9923)
    (xs := segment4_8) (ys := primes4_9) (by decide) (by decide)
    segment4_8_eq primes4_9_eq

private def primes4_7 : List ℕ := segment4_7 ++ primes4_8

private theorem primes4_7_eq : primesIn 8521 9923 = primes4_7 := by
  unfold primes4_7
  exact primesIn_join_checked (a := 8521) (b := 8721) (c := 9923)
    (xs := segment4_7) (ys := primes4_8) (by decide) (by decide)
    segment4_7_eq primes4_8_eq

private def primes4_6 : List ℕ := segment4_6 ++ primes4_7

private theorem primes4_6_eq : primesIn 8321 9923 = primes4_6 := by
  unfold primes4_6
  exact primesIn_join_checked (a := 8321) (b := 8521) (c := 9923)
    (xs := segment4_6) (ys := primes4_7) (by decide) (by decide)
    segment4_6_eq primes4_7_eq

private def primes4_5 : List ℕ := segment4_5 ++ primes4_6

private theorem primes4_5_eq : primesIn 8121 9923 = primes4_5 := by
  unfold primes4_5
  exact primesIn_join_checked (a := 8121) (b := 8321) (c := 9923)
    (xs := segment4_5) (ys := primes4_6) (by decide) (by decide)
    segment4_5_eq primes4_6_eq

private def primes4_4 : List ℕ := segment4_4 ++ primes4_5

private theorem primes4_4_eq : primesIn 7921 9923 = primes4_4 := by
  unfold primes4_4
  exact primesIn_join_checked (a := 7921) (b := 8121) (c := 9923)
    (xs := segment4_4) (ys := primes4_5) (by decide) (by decide)
    segment4_4_eq primes4_5_eq

private def primes4_3 : List ℕ := segment4_3 ++ primes4_4

private theorem primes4_3_eq : primesIn 7721 9923 = primes4_3 := by
  unfold primes4_3
  exact primesIn_join_checked (a := 7721) (b := 7921) (c := 9923)
    (xs := segment4_3) (ys := primes4_4) (by decide) (by decide)
    segment4_3_eq primes4_4_eq

private def primes4_2 : List ℕ := segment4_2 ++ primes4_3

private theorem primes4_2_eq : primesIn 7521 9923 = primes4_2 := by
  unfold primes4_2
  exact primesIn_join_checked (a := 7521) (b := 7721) (c := 9923)
    (xs := segment4_2) (ys := primes4_3) (by decide) (by decide)
    segment4_2_eq primes4_3_eq

private def primes4_1 : List ℕ := segment4_1 ++ primes4_2

private theorem primes4_1_eq : primesIn 7321 9923 = primes4_1 := by
  unfold primes4_1
  exact primesIn_join_checked (a := 7321) (b := 7521) (c := 9923)
    (xs := segment4_1) (ys := primes4_2) (by decide) (by decide)
    segment4_1_eq primes4_2_eq

private def primes4_0 : List ℕ := segment4_0 ++ primes4_1

private theorem primes4_0_eq : primesIn 7121 9923 = primes4_0 := by
  unfold primes4_0
  exact primesIn_join_checked (a := 7121) (b := 7321) (c := 9923)
    (xs := segment4_0) (ys := primes4_1) (by decide) (by decide)
    segment4_0_eq primes4_1_eq

private def lengths4 : List ℕ := [3, 2, 3, 9, 1, 3, 3, 2, 1, 1, 2, 1, 3, 15, 5, 2, 1, 3, 7, 3, 1, 3, 2, 3, 1, 1, 5, 2, 4, 2, 1, 1, 3, 1, 3, 8, 1, 4, 1, 7, 3, 4, 2, 1, 6, 4, 2, 2, 1, 6, 3, 3, 3, 2, 10, 6, 2, 2, 6, 3, 2, 5, 3, 5, 1, 5, 1, 2, 3, 3, 3, 3, 2, 2, 1, 4, 3, 4, 2, 10, 5, 2, 2, 4, 1, 1, 5, 2, 1, 4, 2, 4, 2, 3, 3, 3, 3, 1, 2, 2]

theorem clusterBlock4 :
    VerifiedClusterBlock ⟨200, 7121, some 7109⟩ ⟨300, 9923, some 9907⟩ := by
  refine ⟨primes4_0, lengths4, primes4_0_eq, ?_, by decide +kernel⟩
  exact (encodedLengths_eq 200 100 (by decide) (by decide +kernel)).trans (by decide +kernel)
