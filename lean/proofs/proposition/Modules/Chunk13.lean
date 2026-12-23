import Blocks

private def segment65_0 : List ℕ := [176641, 176651, 176677, 176699, 176711, 176713, 176741, 176747, 176753, 176777, 176779, 176789, 176791, 176797, 176807, 176809, 176819]

private theorem segment65_0_eq : primesIn 176641 176841 = segment65_0 := by decide +kernel

private def segment65_1 : List ℕ := [176849, 176857, 176887, 176899, 176903, 176921, 176923, 176927, 176933, 176951, 176977, 176983, 176989, 177007, 177011, 177013, 177019]

private theorem segment65_1_eq : primesIn 176841 177041 = segment65_1 := by decide +kernel

private def segment65_2 : List ℕ := [177043, 177091, 177101, 177109, 177113, 177127, 177131, 177167, 177173, 177209, 177211, 177217, 177223, 177239]

private theorem segment65_2_eq : primesIn 177041 177241 = segment65_2 := by decide +kernel

private def segment65_3 : List ℕ := [177257, 177269, 177283, 177301, 177319, 177323, 177337, 177347, 177379, 177383, 177409, 177421, 177427, 177431, 177433]

private theorem segment65_3_eq : primesIn 177241 177441 = segment65_3 := by decide +kernel

private def segment65_4 : List ℕ := [177467, 177473, 177481, 177487, 177493, 177511, 177533, 177539, 177553, 177589, 177601, 177623]

private theorem segment65_4_eq : primesIn 177441 177641 = segment65_4 := by decide +kernel

private def segment65_5 : List ℕ := [177647, 177677, 177679, 177691, 177739, 177743, 177761, 177763, 177787, 177791, 177797, 177811, 177823, 177839]

private theorem segment65_5_eq : primesIn 177641 177841 = segment65_5 := by decide +kernel

private def segment65_6 : List ℕ := [177841, 177883, 177887, 177889, 177893, 177907, 177913, 177917, 177929, 177943, 177949, 177953, 177967, 177979, 178001, 178021, 178037, 178039]

private theorem segment65_6_eq : primesIn 177841 178041 = segment65_6 := by decide +kernel

private def segment65_7 : List ℕ := [178067, 178069, 178091, 178093, 178103, 178117, 178127, 178141, 178151, 178169, 178183, 178187, 178207, 178223, 178231]

private theorem segment65_7_eq : primesIn 178041 178241 = segment65_7 := by decide +kernel

private def segment65_8 : List ℕ := [178247, 178249, 178259, 178261, 178289, 178301, 178307, 178327, 178333, 178349, 178351, 178361, 178393, 178397, 178403, 178417, 178439]

private theorem segment65_8_eq : primesIn 178241 178441 = segment65_8 := by decide +kernel

private def segment65_9 : List ℕ := [178441, 178447, 178469, 178481, 178487, 178489, 178501, 178513, 178531, 178537, 178559, 178561, 178567, 178571, 178597, 178601, 178603, 178609, 178613, 178621, 178627, 178639]

private theorem segment65_9_eq : primesIn 178441 178641 = segment65_9 := by decide +kernel

private def segment65_10 : List ℕ := [178643, 178681, 178691, 178693, 178697, 178753, 178757, 178781, 178793, 178799, 178807, 178813, 178817, 178819, 178831]

private theorem segment65_10_eq : primesIn 178641 178841 = segment65_10 := by decide +kernel

private def segment65_11 : List ℕ := [178853, 178859, 178873, 178877, 178889, 178897, 178903, 178907, 178909, 178921, 178931, 178933, 178939, 178951, 178973, 178987, 179021, 179029, 179033]

private theorem segment65_11_eq : primesIn 178841 179041 = segment65_11 := by decide +kernel

private def segment65_12 : List ℕ := [179041, 179051, 179057, 179083, 179089, 179099, 179107, 179111, 179119, 179143, 179161, 179167, 179173, 179203, 179209, 179213, 179233]

private theorem segment65_12_eq : primesIn 179041 179241 = segment65_12 := by decide +kernel

private def segment65_13 : List ℕ := [179243, 179261, 179269, 179281, 179287, 179317, 179321, 179327, 179351, 179357, 179369]

private theorem segment65_13_eq : primesIn 179241 179381 = segment65_13 := by decide +kernel

private def primes65_13 : List ℕ := segment65_13

private theorem primes65_13_eq : primesIn 179241 179381 = primes65_13 :=
  segment65_13_eq

private def primes65_12 : List ℕ := segment65_12 ++ primes65_13

private theorem primes65_12_eq : primesIn 179041 179381 = primes65_12 := by
  unfold primes65_12
  exact primesIn_join_checked (a := 179041) (b := 179241) (c := 179381)
    (xs := segment65_12) (ys := primes65_13) (by decide) (by decide)
    segment65_12_eq primes65_13_eq

private def primes65_11 : List ℕ := segment65_11 ++ primes65_12

private theorem primes65_11_eq : primesIn 178841 179381 = primes65_11 := by
  unfold primes65_11
  exact primesIn_join_checked (a := 178841) (b := 179041) (c := 179381)
    (xs := segment65_11) (ys := primes65_12) (by decide) (by decide)
    segment65_11_eq primes65_12_eq

private def primes65_10 : List ℕ := segment65_10 ++ primes65_11

private theorem primes65_10_eq : primesIn 178641 179381 = primes65_10 := by
  unfold primes65_10
  exact primesIn_join_checked (a := 178641) (b := 178841) (c := 179381)
    (xs := segment65_10) (ys := primes65_11) (by decide) (by decide)
    segment65_10_eq primes65_11_eq

private def primes65_9 : List ℕ := segment65_9 ++ primes65_10

private theorem primes65_9_eq : primesIn 178441 179381 = primes65_9 := by
  unfold primes65_9
  exact primesIn_join_checked (a := 178441) (b := 178641) (c := 179381)
    (xs := segment65_9) (ys := primes65_10) (by decide) (by decide)
    segment65_9_eq primes65_10_eq

private def primes65_8 : List ℕ := segment65_8 ++ primes65_9

private theorem primes65_8_eq : primesIn 178241 179381 = primes65_8 := by
  unfold primes65_8
  exact primesIn_join_checked (a := 178241) (b := 178441) (c := 179381)
    (xs := segment65_8) (ys := primes65_9) (by decide) (by decide)
    segment65_8_eq primes65_9_eq

private def primes65_7 : List ℕ := segment65_7 ++ primes65_8

private theorem primes65_7_eq : primesIn 178041 179381 = primes65_7 := by
  unfold primes65_7
  exact primesIn_join_checked (a := 178041) (b := 178241) (c := 179381)
    (xs := segment65_7) (ys := primes65_8) (by decide) (by decide)
    segment65_7_eq primes65_8_eq

private def primes65_6 : List ℕ := segment65_6 ++ primes65_7

private theorem primes65_6_eq : primesIn 177841 179381 = primes65_6 := by
  unfold primes65_6
  exact primesIn_join_checked (a := 177841) (b := 178041) (c := 179381)
    (xs := segment65_6) (ys := primes65_7) (by decide) (by decide)
    segment65_6_eq primes65_7_eq

private def primes65_5 : List ℕ := segment65_5 ++ primes65_6

private theorem primes65_5_eq : primesIn 177641 179381 = primes65_5 := by
  unfold primes65_5
  exact primesIn_join_checked (a := 177641) (b := 177841) (c := 179381)
    (xs := segment65_5) (ys := primes65_6) (by decide) (by decide)
    segment65_5_eq primes65_6_eq

private def primes65_4 : List ℕ := segment65_4 ++ primes65_5

private theorem primes65_4_eq : primesIn 177441 179381 = primes65_4 := by
  unfold primes65_4
  exact primesIn_join_checked (a := 177441) (b := 177641) (c := 179381)
    (xs := segment65_4) (ys := primes65_5) (by decide) (by decide)
    segment65_4_eq primes65_5_eq

private def primes65_3 : List ℕ := segment65_3 ++ primes65_4

private theorem primes65_3_eq : primesIn 177241 179381 = primes65_3 := by
  unfold primes65_3
  exact primesIn_join_checked (a := 177241) (b := 177441) (c := 179381)
    (xs := segment65_3) (ys := primes65_4) (by decide) (by decide)
    segment65_3_eq primes65_4_eq

private def primes65_2 : List ℕ := segment65_2 ++ primes65_3

private theorem primes65_2_eq : primesIn 177041 179381 = primes65_2 := by
  unfold primes65_2
  exact primesIn_join_checked (a := 177041) (b := 177241) (c := 179381)
    (xs := segment65_2) (ys := primes65_3) (by decide) (by decide)
    segment65_2_eq primes65_3_eq

private def primes65_1 : List ℕ := segment65_1 ++ primes65_2

private theorem primes65_1_eq : primesIn 176841 179381 = primes65_1 := by
  unfold primes65_1
  exact primesIn_join_checked (a := 176841) (b := 177041) (c := 179381)
    (xs := segment65_1) (ys := primes65_2) (by decide) (by decide)
    segment65_1_eq primes65_2_eq

private def primes65_0 : List ℕ := segment65_0 ++ primes65_1

private theorem primes65_0_eq : primesIn 176641 179381 = primes65_0 := by
  unfold primes65_0
  exact primesIn_join_checked (a := 176641) (b := 176841) (c := 179381)
    (xs := segment65_0) (ys := primes65_1) (by decide) (by decide)
    segment65_0_eq primes65_1_eq

private def lengths65 : List ℕ := [2, 1, 1, 2, 3, 8, 2, 1, 2, 4, 1, 3, 4, 1, 4, 2, 2, 4, 1, 1, 1, 1, 1, 2, 2, 2, 1, 4, 5, 1, 2, 1, 1, 1, 1, 1, 2, 1, 2, 2, 3, 1, 1, 2, 4, 3, 1, 3, 1, 1, 1, 1, 2, 2, 3, 2, 2, 1, 2, 1, 2, 4, 1, 2, 2, 3, 3, 1, 3, 1, 3, 1, 1, 2, 4, 7, 2, 4, 2, 1, 6, 1, 2, 2, 5, 4, 1, 1, 1, 6, 6, 1, 3, 3, 2, 2, 2, 3, 2, 1]

theorem clusterBlock65 :
    VerifiedClusterBlock ⟨6300, 176641, some 176629⟩ ⟨6400, 179381, some 179369⟩ := by
  refine ⟨primes65_0, lengths65, primes65_0_eq, ?_, by decide +kernel⟩
  exact (encodedLengths_eq 6300 100 (by decide) (by decide +kernel)).trans (by decide +kernel)

private def segment66_0 : List ℕ := [179381, 179383, 179393, 179407, 179411, 179429, 179437, 179441, 179453, 179461, 179471, 179479, 179483, 179497, 179519, 179527, 179533, 179549, 179563, 179573, 179579]

private theorem segment66_0_eq : primesIn 179381 179581 = segment66_0 := by decide +kernel

private def segment66_1 : List ℕ := [179581, 179591, 179593, 179603, 179623, 179633, 179651, 179657, 179659, 179671, 179687, 179689, 179693, 179717, 179719, 179737, 179743, 179749, 179779]

private theorem segment66_1_eq : primesIn 179581 179781 = segment66_1 := by decide +kernel

private def segment66_2 : List ℕ := [179801, 179807, 179813, 179819, 179821, 179827, 179833, 179849, 179897, 179899, 179903, 179909, 179917, 179923, 179939, 179947, 179951, 179953, 179957, 179969]

private theorem segment66_2_eq : primesIn 179781 179981 = segment66_2 := by decide +kernel

private def segment66_3 : List ℕ := [179981, 179989, 179999, 180001, 180007, 180023, 180043, 180053, 180071, 180073, 180077, 180097, 180137, 180161, 180179]

private theorem segment66_3_eq : primesIn 179981 180181 = segment66_3 := by decide +kernel

private def segment66_4 : List ℕ := [180181, 180211, 180221, 180233, 180239, 180241, 180247, 180259, 180263, 180281, 180287, 180289, 180307, 180311, 180317, 180331, 180337, 180347, 180361, 180371, 180379]

private theorem segment66_4_eq : primesIn 180181 180381 = segment66_4 := by decide +kernel

private def segment66_5 : List ℕ := [180391, 180413, 180419, 180437, 180463, 180473, 180491, 180497, 180503, 180511, 180533, 180539, 180541, 180547, 180563, 180569]

private theorem segment66_5_eq : primesIn 180381 180581 = segment66_5 := by decide +kernel

private def segment66_6 : List ℕ := [180617, 180623, 180629, 180647, 180667, 180679, 180701, 180731, 180749, 180751, 180773, 180779]

private theorem segment66_6_eq : primesIn 180581 180781 = segment66_6 := by decide +kernel

private def segment66_7 : List ℕ := [180793, 180797, 180799, 180811, 180847, 180871, 180883, 180907, 180949, 180959]

private theorem segment66_7_eq : primesIn 180781 180981 = segment66_7 := by decide +kernel

private def segment66_8 : List ℕ := [181001, 181003, 181019, 181031, 181039, 181061, 181063, 181081, 181087, 181123, 181141, 181157]

private theorem segment66_8_eq : primesIn 180981 181181 = segment66_8 := by decide +kernel

private def segment66_9 : List ℕ := [181183, 181193, 181199, 181201, 181211, 181213, 181219, 181243, 181253, 181273, 181277, 181283, 181297, 181301, 181303, 181361]

private theorem segment66_9_eq : primesIn 181181 181381 = segment66_9 := by decide +kernel

private def segment66_10 : List ℕ := [181387, 181397, 181399, 181409, 181421, 181439, 181457, 181459, 181499, 181501, 181513, 181523, 181537, 181549, 181553]

private theorem segment66_10_eq : primesIn 181381 181581 = segment66_10 := by decide +kernel

private def segment66_11 : List ℕ := [181603, 181607, 181609, 181619, 181639, 181667, 181669, 181693, 181711, 181717, 181721, 181729, 181739, 181751, 181757, 181759, 181763, 181777]

private theorem segment66_11_eq : primesIn 181581 181781 = segment66_11 := by decide +kernel

private def segment66_12 : List ℕ := [181787, 181789, 181813, 181837, 181871, 181873, 181889, 181891, 181903, 181913, 181919, 181927, 181931, 181943, 181957, 181967]

private theorem segment66_12_eq : primesIn 181781 181981 = segment66_12 := by decide +kernel

private def segment66_13 : List ℕ := [181981, 181997, 182009, 182011, 182027, 182029, 182041, 182047, 182057, 182059, 182089, 182099, 182101, 182107, 182111, 182123, 182129, 182131, 182141, 182159, 182167, 182177, 182179]

private theorem segment66_13_eq : primesIn 181981 182181 = segment66_13 := by decide +kernel

private def segment66_14 : List ℕ := []

private theorem segment66_14_eq : primesIn 182181 182201 = segment66_14 := by decide +kernel

private def primes66_14 : List ℕ := segment66_14

private theorem primes66_14_eq : primesIn 182181 182201 = primes66_14 :=
  segment66_14_eq

private def primes66_13 : List ℕ := segment66_13 ++ primes66_14

private theorem primes66_13_eq : primesIn 181981 182201 = primes66_13 := by
  unfold primes66_13
  exact primesIn_join_checked (a := 181981) (b := 182181) (c := 182201)
    (xs := segment66_13) (ys := primes66_14) (by decide) (by decide)
    segment66_13_eq primes66_14_eq

private def primes66_12 : List ℕ := segment66_12 ++ primes66_13

private theorem primes66_12_eq : primesIn 181781 182201 = primes66_12 := by
  unfold primes66_12
  exact primesIn_join_checked (a := 181781) (b := 181981) (c := 182201)
    (xs := segment66_12) (ys := primes66_13) (by decide) (by decide)
    segment66_12_eq primes66_13_eq

private def primes66_11 : List ℕ := segment66_11 ++ primes66_12

private theorem primes66_11_eq : primesIn 181581 182201 = primes66_11 := by
  unfold primes66_11
  exact primesIn_join_checked (a := 181581) (b := 181781) (c := 182201)
    (xs := segment66_11) (ys := primes66_12) (by decide) (by decide)
    segment66_11_eq primes66_12_eq

private def primes66_10 : List ℕ := segment66_10 ++ primes66_11

private theorem primes66_10_eq : primesIn 181381 182201 = primes66_10 := by
  unfold primes66_10
  exact primesIn_join_checked (a := 181381) (b := 181581) (c := 182201)
    (xs := segment66_10) (ys := primes66_11) (by decide) (by decide)
    segment66_10_eq primes66_11_eq

private def primes66_9 : List ℕ := segment66_9 ++ primes66_10

private theorem primes66_9_eq : primesIn 181181 182201 = primes66_9 := by
  unfold primes66_9
  exact primesIn_join_checked (a := 181181) (b := 181381) (c := 182201)
    (xs := segment66_9) (ys := primes66_10) (by decide) (by decide)
    segment66_9_eq primes66_10_eq

private def primes66_8 : List ℕ := segment66_8 ++ primes66_9

private theorem primes66_8_eq : primesIn 180981 182201 = primes66_8 := by
  unfold primes66_8
  exact primesIn_join_checked (a := 180981) (b := 181181) (c := 182201)
    (xs := segment66_8) (ys := primes66_9) (by decide) (by decide)
    segment66_8_eq primes66_9_eq

private def primes66_7 : List ℕ := segment66_7 ++ primes66_8

private theorem primes66_7_eq : primesIn 180781 182201 = primes66_7 := by
  unfold primes66_7
  exact primesIn_join_checked (a := 180781) (b := 180981) (c := 182201)
    (xs := segment66_7) (ys := primes66_8) (by decide) (by decide)
    segment66_7_eq primes66_8_eq

private def primes66_6 : List ℕ := segment66_6 ++ primes66_7

private theorem primes66_6_eq : primesIn 180581 182201 = primes66_6 := by
  unfold primes66_6
  exact primesIn_join_checked (a := 180581) (b := 180781) (c := 182201)
    (xs := segment66_6) (ys := primes66_7) (by decide) (by decide)
    segment66_6_eq primes66_7_eq

private def primes66_5 : List ℕ := segment66_5 ++ primes66_6

private theorem primes66_5_eq : primesIn 180381 182201 = primes66_5 := by
  unfold primes66_5
  exact primesIn_join_checked (a := 180381) (b := 180581) (c := 182201)
    (xs := segment66_5) (ys := primes66_6) (by decide) (by decide)
    segment66_5_eq primes66_6_eq

private def primes66_4 : List ℕ := segment66_4 ++ primes66_5

private theorem primes66_4_eq : primesIn 180181 182201 = primes66_4 := by
  unfold primes66_4
  exact primesIn_join_checked (a := 180181) (b := 180381) (c := 182201)
    (xs := segment66_4) (ys := primes66_5) (by decide) (by decide)
    segment66_4_eq primes66_5_eq

private def primes66_3 : List ℕ := segment66_3 ++ primes66_4

private theorem primes66_3_eq : primesIn 179981 182201 = primes66_3 := by
  unfold primes66_3
  exact primesIn_join_checked (a := 179981) (b := 180181) (c := 182201)
    (xs := segment66_3) (ys := primes66_4) (by decide) (by decide)
    segment66_3_eq primes66_4_eq

private def primes66_2 : List ℕ := segment66_2 ++ primes66_3

private theorem primes66_2_eq : primesIn 179781 182201 = primes66_2 := by
  unfold primes66_2
  exact primesIn_join_checked (a := 179781) (b := 179981) (c := 182201)
    (xs := segment66_2) (ys := primes66_3) (by decide) (by decide)
    segment66_2_eq primes66_3_eq

private def primes66_1 : List ℕ := segment66_1 ++ primes66_2

private theorem primes66_1_eq : primesIn 179581 182201 = primes66_1 := by
  unfold primes66_1
  exact primesIn_join_checked (a := 179581) (b := 179781) (c := 182201)
    (xs := segment66_1) (ys := primes66_2) (by decide) (by decide)
    segment66_1_eq primes66_2_eq

private def primes66_0 : List ℕ := segment66_0 ++ primes66_1

private theorem primes66_0_eq : primesIn 179381 182201 = primes66_0 := by
  unfold primes66_0
  exact primesIn_join_checked (a := 179381) (b := 179581) (c := 182201)
    (xs := segment66_0) (ys := primes66_1) (by decide) (by decide)
    segment66_0_eq primes66_1_eq

private def lengths66 : List ℕ := [3, 2, 3, 5, 1, 3, 1, 7, 2, 3, 1, 3, 2, 3, 1, 7, 1, 6, 5, 1, 5, 1, 2, 3, 1, 1, 1, 2, 2, 4, 2, 3, 3, 3, 3, 1, 2, 1, 2, 4, 4, 2, 3, 1, 1, 1, 1, 1, 2, 2, 3, 1, 1, 1, 1, 1, 2, 2, 1, 2, 2, 2, 1, 1, 1, 7, 2, 3, 3, 1, 4, 1, 1, 2, 2, 2, 1, 2, 4, 1, 2, 1, 5, 4, 3, 1, 1, 2, 2, 5, 1, 2, 1, 1, 2, 2, 4, 5, 4, 4]

theorem clusterBlock66 :
    VerifiedClusterBlock ⟨6400, 179381, some 179369⟩ ⟨6500, 182201, some 182179⟩ := by
  refine ⟨primes66_0, lengths66, primes66_0_eq, ?_, by decide +kernel⟩
  exact (encodedLengths_eq 6400 100 (by decide) (by decide +kernel)).trans (by decide +kernel)

private def segment67_0 : List ℕ := [182201, 182209, 182233, 182239, 182243, 182261, 182279, 182297, 182309, 182333, 182339, 182341, 182353, 182387, 182389]

private theorem segment67_0_eq : primesIn 182201 182401 = segment67_0 := by decide +kernel

private def segment67_1 : List ℕ := [182417, 182423, 182431, 182443, 182453, 182467, 182471, 182473, 182489, 182503, 182509, 182519, 182537, 182549, 182561, 182579, 182587, 182593, 182599]

private theorem segment67_1_eq : primesIn 182401 182601 = segment67_1 := by decide +kernel

private def segment67_2 : List ℕ := [182603, 182617, 182627, 182639, 182641, 182653, 182657, 182659, 182681, 182687, 182701, 182711, 182713, 182747, 182773, 182779, 182789]

private theorem segment67_2_eq : primesIn 182601 182801 = segment67_2 := by decide +kernel

private def segment67_3 : List ℕ := [182803, 182813, 182821, 182839, 182851, 182857, 182867, 182887, 182893, 182899, 182921, 182927, 182929, 182933, 182953, 182957, 182969, 182981, 182999]

private theorem segment67_3_eq : primesIn 182801 183001 = segment67_3 := by decide +kernel

private def segment67_4 : List ℕ := [183023, 183037, 183041, 183047, 183059, 183067, 183089, 183091, 183119, 183151, 183167, 183191]

private theorem segment67_4_eq : primesIn 183001 183201 = segment67_4 := by decide +kernel

private def segment67_5 : List ℕ := [183203, 183247, 183259, 183263, 183283, 183289, 183299, 183301, 183307, 183317, 183319, 183329, 183343, 183349, 183361, 183373, 183377, 183383, 183389, 183397]

private theorem segment67_5_eq : primesIn 183201 183401 = segment67_5 := by decide +kernel

private def segment67_6 : List ℕ := [183437, 183439, 183451, 183461, 183473, 183479, 183487, 183497, 183499, 183503, 183509, 183511, 183523, 183527, 183569, 183571, 183577, 183581, 183587, 183593]

private theorem segment67_6_eq : primesIn 183401 183601 = segment67_6 := by decide +kernel

private def segment67_7 : List ℕ := [183611, 183637, 183661, 183683, 183691, 183697, 183707, 183709, 183713, 183761, 183763, 183797]

private theorem segment67_7_eq : primesIn 183601 183801 = segment67_7 := by decide +kernel

private def segment67_8 : List ℕ := [183809, 183823, 183829, 183871, 183877, 183881, 183907, 183917, 183919, 183943, 183949, 183959, 183971, 183973, 183979]

private theorem segment67_8_eq : primesIn 183801 184001 = segment67_8 := by decide +kernel

private def segment67_9 : List ℕ := [184003, 184007, 184013, 184031, 184039, 184043, 184057, 184073, 184081, 184087, 184111, 184117, 184133, 184153, 184157, 184181, 184187, 184189, 184199]

private theorem segment67_9_eq : primesIn 184001 184201 = segment67_9 := by decide +kernel

private def segment67_10 : List ℕ := [184211, 184231, 184241, 184259, 184271, 184273, 184279, 184291, 184309, 184321, 184333, 184337, 184351, 184369]

private theorem segment67_10_eq : primesIn 184201 184401 = segment67_10 := by decide +kernel

private def segment67_11 : List ℕ := [184409, 184417, 184441, 184447, 184463, 184477, 184487, 184489, 184511, 184517, 184523, 184553, 184559, 184567, 184571, 184577]

private theorem segment67_11_eq : primesIn 184401 184601 = segment67_11 := by decide +kernel

private def segment67_12 : List ℕ := [184607, 184609, 184627, 184631, 184633, 184649, 184651, 184669, 184687, 184693, 184703, 184711, 184721, 184727, 184733, 184753, 184777]

private theorem segment67_12_eq : primesIn 184601 184801 = segment67_12 := by decide +kernel

private def segment67_13 : List ℕ := [184823, 184829, 184831, 184837, 184843, 184859, 184879]

private theorem segment67_13_eq : primesIn 184801 184901 = segment67_13 := by decide +kernel

private def primes67_13 : List ℕ := segment67_13

private theorem primes67_13_eq : primesIn 184801 184901 = primes67_13 :=
  segment67_13_eq

private def primes67_12 : List ℕ := segment67_12 ++ primes67_13

private theorem primes67_12_eq : primesIn 184601 184901 = primes67_12 := by
  unfold primes67_12
  exact primesIn_join_checked (a := 184601) (b := 184801) (c := 184901)
    (xs := segment67_12) (ys := primes67_13) (by decide) (by decide)
    segment67_12_eq primes67_13_eq

private def primes67_11 : List ℕ := segment67_11 ++ primes67_12

private theorem primes67_11_eq : primesIn 184401 184901 = primes67_11 := by
  unfold primes67_11
  exact primesIn_join_checked (a := 184401) (b := 184601) (c := 184901)
    (xs := segment67_11) (ys := primes67_12) (by decide) (by decide)
    segment67_11_eq primes67_12_eq

private def primes67_10 : List ℕ := segment67_10 ++ primes67_11

private theorem primes67_10_eq : primesIn 184201 184901 = primes67_10 := by
  unfold primes67_10
  exact primesIn_join_checked (a := 184201) (b := 184401) (c := 184901)
    (xs := segment67_10) (ys := primes67_11) (by decide) (by decide)
    segment67_10_eq primes67_11_eq

private def primes67_9 : List ℕ := segment67_9 ++ primes67_10

private theorem primes67_9_eq : primesIn 184001 184901 = primes67_9 := by
  unfold primes67_9
  exact primesIn_join_checked (a := 184001) (b := 184201) (c := 184901)
    (xs := segment67_9) (ys := primes67_10) (by decide) (by decide)
    segment67_9_eq primes67_10_eq

private def primes67_8 : List ℕ := segment67_8 ++ primes67_9

private theorem primes67_8_eq : primesIn 183801 184901 = primes67_8 := by
  unfold primes67_8
  exact primesIn_join_checked (a := 183801) (b := 184001) (c := 184901)
    (xs := segment67_8) (ys := primes67_9) (by decide) (by decide)
    segment67_8_eq primes67_9_eq

private def primes67_7 : List ℕ := segment67_7 ++ primes67_8

private theorem primes67_7_eq : primesIn 183601 184901 = primes67_7 := by
  unfold primes67_7
  exact primesIn_join_checked (a := 183601) (b := 183801) (c := 184901)
    (xs := segment67_7) (ys := primes67_8) (by decide) (by decide)
    segment67_7_eq primes67_8_eq

private def primes67_6 : List ℕ := segment67_6 ++ primes67_7

private theorem primes67_6_eq : primesIn 183401 184901 = primes67_6 := by
  unfold primes67_6
  exact primesIn_join_checked (a := 183401) (b := 183601) (c := 184901)
    (xs := segment67_6) (ys := primes67_7) (by decide) (by decide)
    segment67_6_eq primes67_7_eq

private def primes67_5 : List ℕ := segment67_5 ++ primes67_6

private theorem primes67_5_eq : primesIn 183201 184901 = primes67_5 := by
  unfold primes67_5
  exact primesIn_join_checked (a := 183201) (b := 183401) (c := 184901)
    (xs := segment67_5) (ys := primes67_6) (by decide) (by decide)
    segment67_5_eq primes67_6_eq

private def primes67_4 : List ℕ := segment67_4 ++ primes67_5

private theorem primes67_4_eq : primesIn 183001 184901 = primes67_4 := by
  unfold primes67_4
  exact primesIn_join_checked (a := 183001) (b := 183201) (c := 184901)
    (xs := segment67_4) (ys := primes67_5) (by decide) (by decide)
    segment67_4_eq primes67_5_eq

private def primes67_3 : List ℕ := segment67_3 ++ primes67_4

private theorem primes67_3_eq : primesIn 182801 184901 = primes67_3 := by
  unfold primes67_3
  exact primesIn_join_checked (a := 182801) (b := 183001) (c := 184901)
    (xs := segment67_3) (ys := primes67_4) (by decide) (by decide)
    segment67_3_eq primes67_4_eq

private def primes67_2 : List ℕ := segment67_2 ++ primes67_3

private theorem primes67_2_eq : primesIn 182601 184901 = primes67_2 := by
  unfold primes67_2
  exact primesIn_join_checked (a := 182601) (b := 182801) (c := 184901)
    (xs := segment67_2) (ys := primes67_3) (by decide) (by decide)
    segment67_2_eq primes67_3_eq

private def primes67_1 : List ℕ := segment67_1 ++ primes67_2

private theorem primes67_1_eq : primesIn 182401 184901 = primes67_1 := by
  unfold primes67_1
  exact primesIn_join_checked (a := 182401) (b := 182601) (c := 184901)
    (xs := segment67_1) (ys := primes67_2) (by decide) (by decide)
    segment67_1_eq primes67_2_eq

private def primes67_0 : List ℕ := segment67_0 ++ primes67_1

private theorem primes67_0_eq : primesIn 182201 184901 = primes67_0 := by
  unfold primes67_0
  exact primesIn_join_checked (a := 182201) (b := 182401) (c := 184901)
    (xs := segment67_0) (ys := primes67_1) (by decide) (by decide)
    segment67_0_eq primes67_1_eq

private def lengths67 : List ℕ := [2, 3, 1, 1, 1, 1, 3, 1, 2, 3, 2, 3, 1, 3, 1, 1, 1, 5, 2, 2, 3, 2, 3, 1, 3, 3, 1, 3, 3, 4, 2, 1, 1, 1, 1, 3, 2, 2, 1, 1, 1, 1, 1, 1, 2, 8, 2, 1, 5, 2, 2, 8, 2, 6, 1, 1, 1, 6, 2, 1, 1, 2, 3, 3, 3, 3, 3, 3, 1, 3, 2, 1, 2, 4, 1, 2, 1, 3, 1, 1, 1, 2, 1, 1, 2, 2, 1, 3, 3, 5, 2, 3, 2, 1, 7, 1, 1, 5, 1, 1]

theorem clusterBlock67 :
    VerifiedClusterBlock ⟨6500, 182201, some 182179⟩ ⟨6600, 184901, some 184879⟩ := by
  refine ⟨primes67_0, lengths67, primes67_0_eq, ?_, by decide +kernel⟩
  exact (encodedLengths_eq 6500 100 (by decide) (by decide +kernel)).trans (by decide +kernel)

private def segment68_0 : List ℕ := [184901, 184903, 184913, 184949, 184957, 184967, 184969, 184993, 184997, 184999, 185021, 185027, 185051, 185057, 185063, 185069, 185071, 185077, 185089, 185099]

private theorem segment68_0_eq : primesIn 184901 185101 = segment68_0 := by decide +kernel

private def segment68_1 : List ℕ := [185123, 185131, 185137, 185149, 185153, 185161, 185167, 185177, 185183, 185189, 185221, 185233, 185243, 185267, 185291, 185299]

private theorem segment68_1_eq : primesIn 185101 185301 = segment68_1 := by decide +kernel

private def segment68_2 : List ℕ := [185303, 185309, 185323, 185327, 185359, 185363, 185369, 185371, 185401, 185429, 185441, 185467, 185477, 185483, 185491]

private theorem segment68_2_eq : primesIn 185301 185501 = segment68_2 := by decide +kernel

private def segment68_3 : List ℕ := [185519, 185527, 185531, 185533, 185539, 185543, 185551, 185557, 185567, 185569, 185593, 185599, 185621, 185641, 185651, 185677, 185681, 185683, 185693, 185699]

private theorem segment68_3_eq : primesIn 185501 185701 = segment68_3 := by decide +kernel

private def segment68_4 : List ℕ := [185707, 185711, 185723, 185737, 185747, 185749, 185753, 185767, 185789, 185797, 185813, 185819, 185821, 185831, 185833, 185849, 185869, 185873, 185893, 185897]

private theorem segment68_4_eq : primesIn 185701 185901 = segment68_4 := by decide +kernel

private def segment68_5 : List ℕ := [185903, 185917, 185923, 185947, 185951, 185957, 185959, 185971, 185987, 185993, 186007, 186013, 186019, 186023, 186037, 186041, 186049, 186071, 186097]

private theorem segment68_5_eq : primesIn 185901 186101 = segment68_5 := by decide +kernel

private def segment68_6 : List ℕ := [186103, 186107, 186113, 186119, 186149, 186157, 186161, 186163, 186187, 186191, 186211, 186227, 186229, 186239, 186247, 186253, 186259, 186271, 186283, 186299]

private theorem segment68_6_eq : primesIn 186101 186301 = segment68_6 := by decide +kernel

private def segment68_7 : List ℕ := [186301, 186311, 186317, 186343, 186377, 186379, 186391, 186397, 186419, 186437, 186451, 186469, 186479, 186481]

private theorem segment68_7_eq : primesIn 186301 186501 = segment68_7 := by decide +kernel

private def segment68_8 : List ℕ := [186551, 186569, 186581, 186583, 186587, 186601, 186619, 186629, 186647, 186649, 186653, 186671, 186679, 186689]

private theorem segment68_8_eq : primesIn 186501 186701 = segment68_8 := by decide +kernel

private def segment68_9 : List ℕ := [186701, 186707, 186709, 186727, 186733, 186743, 186757, 186761, 186763, 186773, 186793, 186799, 186841, 186859, 186869, 186871, 186877, 186883, 186889]

private theorem segment68_9_eq : primesIn 186701 186901 = segment68_9 := by decide +kernel

private def segment68_10 : List ℕ := [186917, 186947, 186959, 187003, 187009, 187027, 187043, 187049, 187067, 187069, 187073, 187081, 187091]

private theorem segment68_10_eq : primesIn 186901 187101 = segment68_10 := by decide +kernel

private def segment68_11 : List ℕ := [187111, 187123, 187127, 187129, 187133, 187139, 187141, 187163, 187171, 187177, 187181, 187189, 187193, 187211, 187217, 187219, 187223, 187237, 187273, 187277]

private theorem segment68_11_eq : primesIn 187101 187301 = segment68_11 := by decide +kernel

private def segment68_12 : List ℕ := [187303, 187337, 187339, 187349, 187361, 187367, 187373, 187379, 187387, 187393, 187409, 187417, 187423, 187433, 187441, 187463, 187469, 187471, 187477]

private theorem segment68_12_eq : primesIn 187301 187501 = segment68_12 := by decide +kernel

private def segment68_13 : List ℕ := [187507, 187513, 187531, 187547, 187559, 187573, 187597, 187631, 187633, 187637, 187639, 187651, 187661, 187669, 187687, 187699]

private theorem segment68_13_eq : primesIn 187501 187701 = segment68_13 := by decide +kernel

private def segment68_14 : List ℕ := [187711, 187721, 187751, 187763, 187787, 187793, 187823, 187843]

private theorem segment68_14_eq : primesIn 187701 187861 = segment68_14 := by decide +kernel

private def primes68_14 : List ℕ := segment68_14

private theorem primes68_14_eq : primesIn 187701 187861 = primes68_14 :=
  segment68_14_eq

private def primes68_13 : List ℕ := segment68_13 ++ primes68_14

private theorem primes68_13_eq : primesIn 187501 187861 = primes68_13 := by
  unfold primes68_13
  exact primesIn_join_checked (a := 187501) (b := 187701) (c := 187861)
    (xs := segment68_13) (ys := primes68_14) (by decide) (by decide)
    segment68_13_eq primes68_14_eq

private def primes68_12 : List ℕ := segment68_12 ++ primes68_13

private theorem primes68_12_eq : primesIn 187301 187861 = primes68_12 := by
  unfold primes68_12
  exact primesIn_join_checked (a := 187301) (b := 187501) (c := 187861)
    (xs := segment68_12) (ys := primes68_13) (by decide) (by decide)
    segment68_12_eq primes68_13_eq

private def primes68_11 : List ℕ := segment68_11 ++ primes68_12

private theorem primes68_11_eq : primesIn 187101 187861 = primes68_11 := by
  unfold primes68_11
  exact primesIn_join_checked (a := 187101) (b := 187301) (c := 187861)
    (xs := segment68_11) (ys := primes68_12) (by decide) (by decide)
    segment68_11_eq primes68_12_eq

private def primes68_10 : List ℕ := segment68_10 ++ primes68_11

private theorem primes68_10_eq : primesIn 186901 187861 = primes68_10 := by
  unfold primes68_10
  exact primesIn_join_checked (a := 186901) (b := 187101) (c := 187861)
    (xs := segment68_10) (ys := primes68_11) (by decide) (by decide)
    segment68_10_eq primes68_11_eq

private def primes68_9 : List ℕ := segment68_9 ++ primes68_10

private theorem primes68_9_eq : primesIn 186701 187861 = primes68_9 := by
  unfold primes68_9
  exact primesIn_join_checked (a := 186701) (b := 186901) (c := 187861)
    (xs := segment68_9) (ys := primes68_10) (by decide) (by decide)
    segment68_9_eq primes68_10_eq

private def primes68_8 : List ℕ := segment68_8 ++ primes68_9

private theorem primes68_8_eq : primesIn 186501 187861 = primes68_8 := by
  unfold primes68_8
  exact primesIn_join_checked (a := 186501) (b := 186701) (c := 187861)
    (xs := segment68_8) (ys := primes68_9) (by decide) (by decide)
    segment68_8_eq primes68_9_eq

private def primes68_7 : List ℕ := segment68_7 ++ primes68_8

private theorem primes68_7_eq : primesIn 186301 187861 = primes68_7 := by
  unfold primes68_7
  exact primesIn_join_checked (a := 186301) (b := 186501) (c := 187861)
    (xs := segment68_7) (ys := primes68_8) (by decide) (by decide)
    segment68_7_eq primes68_8_eq

private def primes68_6 : List ℕ := segment68_6 ++ primes68_7

private theorem primes68_6_eq : primesIn 186101 187861 = primes68_6 := by
  unfold primes68_6
  exact primesIn_join_checked (a := 186101) (b := 186301) (c := 187861)
    (xs := segment68_6) (ys := primes68_7) (by decide) (by decide)
    segment68_6_eq primes68_7_eq

private def primes68_5 : List ℕ := segment68_5 ++ primes68_6

private theorem primes68_5_eq : primesIn 185901 187861 = primes68_5 := by
  unfold primes68_5
  exact primesIn_join_checked (a := 185901) (b := 186101) (c := 187861)
    (xs := segment68_5) (ys := primes68_6) (by decide) (by decide)
    segment68_5_eq primes68_6_eq

private def primes68_4 : List ℕ := segment68_4 ++ primes68_5

private theorem primes68_4_eq : primesIn 185701 187861 = primes68_4 := by
  unfold primes68_4
  exact primesIn_join_checked (a := 185701) (b := 185901) (c := 187861)
    (xs := segment68_4) (ys := primes68_5) (by decide) (by decide)
    segment68_4_eq primes68_5_eq

private def primes68_3 : List ℕ := segment68_3 ++ primes68_4

private theorem primes68_3_eq : primesIn 185501 187861 = primes68_3 := by
  unfold primes68_3
  exact primesIn_join_checked (a := 185501) (b := 185701) (c := 187861)
    (xs := segment68_3) (ys := primes68_4) (by decide) (by decide)
    segment68_3_eq primes68_4_eq

private def primes68_2 : List ℕ := segment68_2 ++ primes68_3

private theorem primes68_2_eq : primesIn 185301 187861 = primes68_2 := by
  unfold primes68_2
  exact primesIn_join_checked (a := 185301) (b := 185501) (c := 187861)
    (xs := segment68_2) (ys := primes68_3) (by decide) (by decide)
    segment68_2_eq primes68_3_eq

private def primes68_1 : List ℕ := segment68_1 ++ primes68_2

private theorem primes68_1_eq : primesIn 185101 187861 = primes68_1 := by
  unfold primes68_1
  exact primesIn_join_checked (a := 185101) (b := 185301) (c := 187861)
    (xs := segment68_1) (ys := primes68_2) (by decide) (by decide)
    segment68_1_eq primes68_2_eq

private def primes68_0 : List ℕ := segment68_0 ++ primes68_1

private theorem primes68_0_eq : primesIn 184901 187861 = primes68_0 := by
  unfold primes68_0
  exact primesIn_join_checked (a := 184901) (b := 185101) (c := 187861)
    (xs := segment68_0) (ys := primes68_1) (by decide) (by decide)
    segment68_0_eq primes68_1_eq

private def lengths68 : List ℕ := [3, 4, 3, 2, 6, 2, 3, 7, 1, 2, 1, 4, 2, 4, 1, 1, 1, 4, 10, 2, 1, 2, 7, 1, 4, 1, 2, 5, 1, 2, 3, 2, 4, 1, 2, 4, 3, 1, 5, 4, 2, 1, 6, 1, 1, 4, 1, 2, 2, 1, 1, 1, 3, 1, 1, 3, 1, 2, 3, 3, 3, 3, 4, 2, 1, 6, 1, 1, 1, 2, 1, 2, 5, 1, 6, 6, 4, 1, 2, 1, 3, 6, 5, 4, 2, 1, 1, 1, 1, 1, 4, 3, 1, 1, 2, 1, 1, 2, 1, 1]

theorem clusterBlock68 :
    VerifiedClusterBlock ⟨6600, 184901, some 184879⟩ ⟨6700, 187861, some 187843⟩ := by
  refine ⟨primes68_0, lengths68, primes68_0_eq, ?_, by decide +kernel⟩
  exact (encodedLengths_eq 6600 100 (by decide) (by decide +kernel)).trans (by decide +kernel)

private def segment69_0 : List ℕ := [187861, 187871, 187877, 187883, 187897, 187907, 187909, 187921, 187927, 187931, 187951, 187963, 187973, 187987, 188011, 188017, 188021, 188029]

private theorem segment69_0_eq : primesIn 187861 188061 = segment69_0 := by decide +kernel

private def segment69_1 : List ℕ := [188107, 188137, 188143, 188147, 188159, 188171, 188179, 188189, 188197, 188249]

private theorem segment69_1_eq : primesIn 188061 188261 = segment69_1 := by decide +kernel

private def segment69_2 : List ℕ := [188261, 188273, 188281, 188291, 188299, 188303, 188311, 188317, 188323, 188333, 188351, 188359, 188369, 188389, 188401, 188407, 188417, 188431, 188437, 188443, 188459]

private theorem segment69_2_eq : primesIn 188261 188461 = segment69_2 := by decide +kernel

private def segment69_3 : List ℕ := [188473, 188483, 188491, 188519, 188527, 188533, 188563, 188579, 188603, 188609, 188621, 188633, 188653]

private theorem segment69_3_eq : primesIn 188461 188661 = segment69_3 := by decide +kernel

private def segment69_4 : List ℕ := [188677, 188681, 188687, 188693, 188701, 188707, 188711, 188719, 188729, 188753, 188767, 188779, 188791, 188801, 188827, 188831, 188833, 188843, 188857]

private theorem segment69_4_eq : primesIn 188661 188861 = segment69_4 := by decide +kernel

private def segment69_5 : List ℕ := [188861, 188863, 188869, 188891, 188911, 188927, 188933, 188939, 188941, 188953, 188957, 188983, 188999, 189011, 189017, 189019, 189041, 189043]

private theorem segment69_5_eq : primesIn 188861 189061 = segment69_5 := by decide +kernel

private def segment69_6 : List ℕ := [189061, 189067, 189127, 189139, 189149, 189151, 189169, 189187, 189199, 189223, 189229, 189239, 189251, 189253, 189257]

private theorem segment69_6_eq : primesIn 189061 189261 = segment69_6 := by decide +kernel

private def segment69_7 : List ℕ := [189271, 189307, 189311, 189337, 189347, 189349, 189353, 189361, 189377, 189389, 189391, 189401, 189407, 189421, 189433, 189437, 189439]

private theorem segment69_7_eq : primesIn 189261 189461 = segment69_7 := by decide +kernel

private def segment69_8 : List ℕ := [189463, 189467, 189473, 189479, 189491, 189493, 189509, 189517, 189523, 189529, 189547, 189559, 189583, 189593, 189599, 189613, 189617, 189619, 189643, 189653]

private theorem segment69_8_eq : primesIn 189461 189661 = segment69_8 := by decide +kernel

private def segment69_9 : List ℕ := [189661, 189671, 189691, 189697, 189701, 189713, 189733, 189743, 189757, 189767, 189797, 189799, 189817, 189823, 189851, 189853, 189859]

private theorem segment69_9_eq : primesIn 189661 189861 = segment69_9 := by decide +kernel

private def segment69_10 : List ℕ := [189877, 189881, 189887, 189901, 189913, 189929, 189947, 189949, 189961, 189967, 189977, 189983, 189989, 189997, 190027, 190031, 190051]

private theorem segment69_10_eq : primesIn 189861 190061 = segment69_10 := by decide +kernel

private def segment69_11 : List ℕ := [190063, 190093, 190097, 190121, 190129, 190147, 190159, 190181, 190207, 190243, 190249]

private theorem segment69_11_eq : primesIn 190061 190261 = segment69_11 := by decide +kernel

private def segment69_12 : List ℕ := [190261, 190271, 190283, 190297, 190301, 190313, 190321, 190331, 190339, 190357, 190367, 190369, 190387, 190391, 190403, 190409]

private theorem segment69_12_eq : primesIn 190261 190461 = segment69_12 := by decide +kernel

private def segment69_13 : List ℕ := [190471, 190507, 190523, 190529, 190537, 190543, 190573, 190577, 190579, 190583, 190591, 190607, 190613]

private theorem segment69_13_eq : primesIn 190461 190633 = segment69_13 := by decide +kernel

private def primes69_13 : List ℕ := segment69_13

private theorem primes69_13_eq : primesIn 190461 190633 = primes69_13 :=
  segment69_13_eq

private def primes69_12 : List ℕ := segment69_12 ++ primes69_13

private theorem primes69_12_eq : primesIn 190261 190633 = primes69_12 := by
  unfold primes69_12
  exact primesIn_join_checked (a := 190261) (b := 190461) (c := 190633)
    (xs := segment69_12) (ys := primes69_13) (by decide) (by decide)
    segment69_12_eq primes69_13_eq

private def primes69_11 : List ℕ := segment69_11 ++ primes69_12

private theorem primes69_11_eq : primesIn 190061 190633 = primes69_11 := by
  unfold primes69_11
  exact primesIn_join_checked (a := 190061) (b := 190261) (c := 190633)
    (xs := segment69_11) (ys := primes69_12) (by decide) (by decide)
    segment69_11_eq primes69_12_eq

private def primes69_10 : List ℕ := segment69_10 ++ primes69_11

private theorem primes69_10_eq : primesIn 189861 190633 = primes69_10 := by
  unfold primes69_10
  exact primesIn_join_checked (a := 189861) (b := 190061) (c := 190633)
    (xs := segment69_10) (ys := primes69_11) (by decide) (by decide)
    segment69_10_eq primes69_11_eq

private def primes69_9 : List ℕ := segment69_9 ++ primes69_10

private theorem primes69_9_eq : primesIn 189661 190633 = primes69_9 := by
  unfold primes69_9
  exact primesIn_join_checked (a := 189661) (b := 189861) (c := 190633)
    (xs := segment69_9) (ys := primes69_10) (by decide) (by decide)
    segment69_9_eq primes69_10_eq

private def primes69_8 : List ℕ := segment69_8 ++ primes69_9

private theorem primes69_8_eq : primesIn 189461 190633 = primes69_8 := by
  unfold primes69_8
  exact primesIn_join_checked (a := 189461) (b := 189661) (c := 190633)
    (xs := segment69_8) (ys := primes69_9) (by decide) (by decide)
    segment69_8_eq primes69_9_eq

private def primes69_7 : List ℕ := segment69_7 ++ primes69_8

private theorem primes69_7_eq : primesIn 189261 190633 = primes69_7 := by
  unfold primes69_7
  exact primesIn_join_checked (a := 189261) (b := 189461) (c := 190633)
    (xs := segment69_7) (ys := primes69_8) (by decide) (by decide)
    segment69_7_eq primes69_8_eq

private def primes69_6 : List ℕ := segment69_6 ++ primes69_7

private theorem primes69_6_eq : primesIn 189061 190633 = primes69_6 := by
  unfold primes69_6
  exact primesIn_join_checked (a := 189061) (b := 189261) (c := 190633)
    (xs := segment69_6) (ys := primes69_7) (by decide) (by decide)
    segment69_6_eq primes69_7_eq

private def primes69_5 : List ℕ := segment69_5 ++ primes69_6

private theorem primes69_5_eq : primesIn 188861 190633 = primes69_5 := by
  unfold primes69_5
  exact primesIn_join_checked (a := 188861) (b := 189061) (c := 190633)
    (xs := segment69_5) (ys := primes69_6) (by decide) (by decide)
    segment69_5_eq primes69_6_eq

private def primes69_4 : List ℕ := segment69_4 ++ primes69_5

private theorem primes69_4_eq : primesIn 188661 190633 = primes69_4 := by
  unfold primes69_4
  exact primesIn_join_checked (a := 188661) (b := 188861) (c := 190633)
    (xs := segment69_4) (ys := primes69_5) (by decide) (by decide)
    segment69_4_eq primes69_5_eq

private def primes69_3 : List ℕ := segment69_3 ++ primes69_4

private theorem primes69_3_eq : primesIn 188461 190633 = primes69_3 := by
  unfold primes69_3
  exact primesIn_join_checked (a := 188461) (b := 188661) (c := 190633)
    (xs := segment69_3) (ys := primes69_4) (by decide) (by decide)
    segment69_3_eq primes69_4_eq

private def primes69_2 : List ℕ := segment69_2 ++ primes69_3

private theorem primes69_2_eq : primesIn 188261 190633 = primes69_2 := by
  unfold primes69_2
  exact primesIn_join_checked (a := 188261) (b := 188461) (c := 190633)
    (xs := segment69_2) (ys := primes69_3) (by decide) (by decide)
    segment69_2_eq primes69_3_eq

private def primes69_1 : List ℕ := segment69_1 ++ primes69_2

private theorem primes69_1_eq : primesIn 188061 190633 = primes69_1 := by
  unfold primes69_1
  exact primesIn_join_checked (a := 188061) (b := 188261) (c := 190633)
    (xs := segment69_1) (ys := primes69_2) (by decide) (by decide)
    segment69_1_eq primes69_2_eq

private def primes69_0 : List ℕ := segment69_0 ++ primes69_1

private theorem primes69_0_eq : primesIn 187861 190633 = primes69_0 := by
  unfold primes69_0
  exact primesIn_join_checked (a := 187861) (b := 188061) (c := 190633)
    (xs := segment69_0) (ys := primes69_1) (by decide) (by decide)
    segment69_0_eq primes69_1_eq

private def lengths69 : List ℕ := [4, 3, 3, 1, 2, 1, 4, 1, 3, 1, 4, 1, 1, 9, 3, 1, 3, 3, 1, 3, 3, 1, 1, 2, 1, 1, 1, 9, 1, 1, 1, 2, 4, 4, 1, 1, 4, 2, 1, 1, 3, 2, 2, 1, 3, 1, 1, 1, 3, 3, 1, 2, 5, 1, 4, 1, 3, 4, 2, 4, 1, 1, 3, 3, 4, 3, 1, 2, 2, 2, 2, 3, 3, 1, 1, 1, 2, 6, 2, 1, 1, 2, 2, 1, 1, 1, 1, 2, 2, 1, 2, 4, 3, 2, 2, 1, 1, 4, 5, 2]

theorem clusterBlock69 :
    VerifiedClusterBlock ⟨6700, 187861, some 187843⟩ ⟨6800, 190633, some 190613⟩ := by
  refine ⟨primes69_0, lengths69, primes69_0_eq, ?_, by decide +kernel⟩
  exact (encodedLengths_eq 6700 100 (by decide) (by decide +kernel)).trans (by decide +kernel)
