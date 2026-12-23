import Blocks

private def segment35_0 : List ℕ := [93683, 93701, 93703, 93719, 93739, 93761, 93763, 93787, 93809, 93811, 93827, 93851, 93871]

private theorem segment35_0_eq : primesIn 93683 93883 = segment35_0 := by decide +kernel

private def segment35_1 : List ℕ := [93887, 93889, 93893, 93901, 93911, 93913, 93923, 93937, 93941, 93949, 93967, 93971, 93979, 93983, 93997, 94007, 94009, 94033, 94049, 94057, 94063, 94079]

private theorem segment35_1_eq : primesIn 93883 94083 = segment35_1 := by decide +kernel

private def segment35_2 : List ℕ := [94099, 94109, 94111, 94117, 94121, 94151, 94153, 94169, 94201, 94207, 94219, 94229, 94253, 94261, 94273]

private theorem segment35_2_eq : primesIn 94083 94283 = segment35_2 := by decide +kernel

private def segment35_3 : List ℕ := [94291, 94307, 94309, 94321, 94327, 94331, 94343, 94349, 94351, 94379, 94397, 94399, 94421, 94427, 94433, 94439, 94441, 94447, 94463, 94477]

private theorem segment35_3_eq : primesIn 94283 94483 = segment35_3 := by decide +kernel

private def segment35_4 : List ℕ := [94483, 94513, 94529, 94531, 94541, 94543, 94547, 94559, 94561, 94573, 94583, 94597, 94603, 94613, 94621, 94649, 94651]

private theorem segment35_4_eq : primesIn 94483 94683 = segment35_4 := by decide +kernel

private def segment35_5 : List ℕ := [94687, 94693, 94709, 94723, 94727, 94747, 94771, 94777, 94781, 94789, 94793, 94811, 94819, 94823, 94837, 94841, 94847, 94849, 94873]

private theorem segment35_5_eq : primesIn 94683 94883 = segment35_5 := by decide +kernel

private def segment35_6 : List ℕ := [94889, 94903, 94907, 94933, 94949, 94951, 94961, 94993, 94999, 95003, 95009, 95021, 95027, 95063, 95071]

private theorem segment35_6_eq : primesIn 94883 95083 = segment35_6 := by decide +kernel

private def segment35_7 : List ℕ := [95083, 95087, 95089, 95093, 95101, 95107, 95111, 95131, 95143, 95153, 95177, 95189, 95191, 95203, 95213, 95219, 95231, 95233, 95239, 95257, 95261, 95267, 95273, 95279]

private theorem segment35_7_eq : primesIn 95083 95283 = segment35_7 := by decide +kernel

private def segment35_8 : List ℕ := [95287, 95311, 95317, 95327, 95339, 95369, 95383, 95393, 95401, 95413, 95419, 95429, 95441, 95443, 95461, 95467, 95471, 95479]

private theorem segment35_8_eq : primesIn 95283 95483 = segment35_8 := by decide +kernel

private def segment35_9 : List ℕ := [95483, 95507, 95527, 95531, 95539, 95549, 95561, 95569, 95581, 95597, 95603, 95617, 95621, 95629, 95633, 95651]

private theorem segment35_9_eq : primesIn 95483 95683 = segment35_9 := by decide +kernel

private def segment35_10 : List ℕ := [95701, 95707, 95713, 95717, 95723, 95731, 95737, 95747, 95773, 95783, 95789, 95791, 95801, 95803, 95813, 95819, 95857, 95869, 95873, 95881]

private theorem segment35_10_eq : primesIn 95683 95883 = segment35_10 := by decide +kernel

private def segment35_11 : List ℕ := [95891, 95911, 95917, 95923, 95929, 95947, 95957, 95959, 95971, 95987, 95989, 96001, 96013, 96017, 96043, 96053, 96059, 96079]

private theorem segment35_11_eq : primesIn 95883 96083 = segment35_11 := by decide +kernel

private def segment35_12 : List ℕ := [96097, 96137, 96149, 96157, 96167, 96179, 96181, 96199, 96211, 96221, 96223, 96233, 96259, 96263, 96269, 96281]

private theorem segment35_12_eq : primesIn 96083 96283 = segment35_12 := by decide +kernel

private def segment35_13 : List ℕ := [96289, 96293, 96323, 96329, 96331, 96337, 96353, 96377, 96401]

private theorem segment35_13_eq : primesIn 96283 96419 = segment35_13 := by decide +kernel

private def primes35_13 : List ℕ := segment35_13

private theorem primes35_13_eq : primesIn 96283 96419 = primes35_13 :=
  segment35_13_eq

private def primes35_12 : List ℕ := segment35_12 ++ primes35_13

private theorem primes35_12_eq : primesIn 96083 96419 = primes35_12 := by
  unfold primes35_12
  exact primesIn_join_checked (a := 96083) (b := 96283) (c := 96419)
    (xs := segment35_12) (ys := primes35_13) (by decide) (by decide)
    segment35_12_eq primes35_13_eq

private def primes35_11 : List ℕ := segment35_11 ++ primes35_12

private theorem primes35_11_eq : primesIn 95883 96419 = primes35_11 := by
  unfold primes35_11
  exact primesIn_join_checked (a := 95883) (b := 96083) (c := 96419)
    (xs := segment35_11) (ys := primes35_12) (by decide) (by decide)
    segment35_11_eq primes35_12_eq

private def primes35_10 : List ℕ := segment35_10 ++ primes35_11

private theorem primes35_10_eq : primesIn 95683 96419 = primes35_10 := by
  unfold primes35_10
  exact primesIn_join_checked (a := 95683) (b := 95883) (c := 96419)
    (xs := segment35_10) (ys := primes35_11) (by decide) (by decide)
    segment35_10_eq primes35_11_eq

private def primes35_9 : List ℕ := segment35_9 ++ primes35_10

private theorem primes35_9_eq : primesIn 95483 96419 = primes35_9 := by
  unfold primes35_9
  exact primesIn_join_checked (a := 95483) (b := 95683) (c := 96419)
    (xs := segment35_9) (ys := primes35_10) (by decide) (by decide)
    segment35_9_eq primes35_10_eq

private def primes35_8 : List ℕ := segment35_8 ++ primes35_9

private theorem primes35_8_eq : primesIn 95283 96419 = primes35_8 := by
  unfold primes35_8
  exact primesIn_join_checked (a := 95283) (b := 95483) (c := 96419)
    (xs := segment35_8) (ys := primes35_9) (by decide) (by decide)
    segment35_8_eq primes35_9_eq

private def primes35_7 : List ℕ := segment35_7 ++ primes35_8

private theorem primes35_7_eq : primesIn 95083 96419 = primes35_7 := by
  unfold primes35_7
  exact primesIn_join_checked (a := 95083) (b := 95283) (c := 96419)
    (xs := segment35_7) (ys := primes35_8) (by decide) (by decide)
    segment35_7_eq primes35_8_eq

private def primes35_6 : List ℕ := segment35_6 ++ primes35_7

private theorem primes35_6_eq : primesIn 94883 96419 = primes35_6 := by
  unfold primes35_6
  exact primesIn_join_checked (a := 94883) (b := 95083) (c := 96419)
    (xs := segment35_6) (ys := primes35_7) (by decide) (by decide)
    segment35_6_eq primes35_7_eq

private def primes35_5 : List ℕ := segment35_5 ++ primes35_6

private theorem primes35_5_eq : primesIn 94683 96419 = primes35_5 := by
  unfold primes35_5
  exact primesIn_join_checked (a := 94683) (b := 94883) (c := 96419)
    (xs := segment35_5) (ys := primes35_6) (by decide) (by decide)
    segment35_5_eq primes35_6_eq

private def primes35_4 : List ℕ := segment35_4 ++ primes35_5

private theorem primes35_4_eq : primesIn 94483 96419 = primes35_4 := by
  unfold primes35_4
  exact primesIn_join_checked (a := 94483) (b := 94683) (c := 96419)
    (xs := segment35_4) (ys := primes35_5) (by decide) (by decide)
    segment35_4_eq primes35_5_eq

private def primes35_3 : List ℕ := segment35_3 ++ primes35_4

private theorem primes35_3_eq : primesIn 94283 96419 = primes35_3 := by
  unfold primes35_3
  exact primesIn_join_checked (a := 94283) (b := 94483) (c := 96419)
    (xs := segment35_3) (ys := primes35_4) (by decide) (by decide)
    segment35_3_eq primes35_4_eq

private def primes35_2 : List ℕ := segment35_2 ++ primes35_3

private theorem primes35_2_eq : primesIn 94083 96419 = primes35_2 := by
  unfold primes35_2
  exact primesIn_join_checked (a := 94083) (b := 94283) (c := 96419)
    (xs := segment35_2) (ys := primes35_3) (by decide) (by decide)
    segment35_2_eq primes35_3_eq

private def primes35_1 : List ℕ := segment35_1 ++ primes35_2

private theorem primes35_1_eq : primesIn 93883 96419 = primes35_1 := by
  unfold primes35_1
  exact primesIn_join_checked (a := 93883) (b := 94083) (c := 96419)
    (xs := segment35_1) (ys := primes35_2) (by decide) (by decide)
    segment35_1_eq primes35_2_eq

private def primes35_0 : List ℕ := segment35_0 ++ primes35_1

private theorem primes35_0_eq : primesIn 93683 96419 = primes35_0 := by
  unfold primes35_0
  exact primesIn_join_checked (a := 93683) (b := 93883) (c := 96419)
    (xs := segment35_0) (ys := primes35_1) (by decide) (by decide)
    segment35_0_eq primes35_1_eq

private def lengths35 : List ℕ := [1, 2, 1, 1, 2, 1, 2, 1, 1, 1, 7, 3, 4, 3, 1, 3, 1, 5, 2, 1, 2, 2, 2, 1, 1, 2, 3, 3, 1, 2, 6, 1, 2, 1, 5, 2, 2, 4, 2, 2, 1, 2, 1, 5, 3, 4, 1, 1, 2, 1, 3, 4, 2, 2, 7, 1, 2, 1, 2, 3, 3, 6, 3, 1, 1, 3, 3, 2, 5, 1, 4, 2, 1, 2, 4, 1, 8, 8, 1, 4, 4, 3, 1, 2, 1, 2, 3, 1, 1, 1, 3, 2, 1, 4, 3, 3, 4, 1, 1, 1]

theorem clusterBlock35 :
    VerifiedClusterBlock ⟨3300, 93683, some 93637⟩ ⟨3400, 96419, some 96401⟩ := by
  refine ⟨primes35_0, lengths35, primes35_0_eq, ?_, by decide +kernel⟩
  exact (encodedLengths_eq 3300 100 (by decide) (by decide +kernel)).trans (by decide +kernel)

private def segment36_0 : List ℕ := [96419, 96431, 96443, 96451, 96457, 96461, 96469, 96479, 96487, 96493, 96497, 96517, 96527, 96553, 96557, 96581, 96587, 96589, 96601]

private theorem segment36_0_eq : primesIn 96419 96619 = segment36_0 := by decide +kernel

private def segment36_1 : List ℕ := [96643, 96661, 96667, 96671, 96697, 96703, 96731, 96737, 96739, 96749, 96757, 96763, 96769, 96779, 96787, 96797, 96799]

private theorem segment36_1_eq : primesIn 96619 96819 = segment36_1 := by decide +kernel

private def segment36_2 : List ℕ := [96821, 96823, 96827, 96847, 96851, 96857, 96893, 96907, 96911, 96931, 96953, 96959, 96973, 96979, 96989, 96997, 97001, 97003, 97007]

private theorem segment36_2_eq : primesIn 96819 97019 = segment36_2 := by decide +kernel

private def segment36_3 : List ℕ := [97021, 97039, 97073, 97081, 97103, 97117, 97127, 97151, 97157, 97159, 97169, 97171, 97177, 97187, 97213]

private theorem segment36_3_eq : primesIn 97019 97219 = segment36_3 := by decide +kernel

private def segment36_4 : List ℕ := [97231, 97241, 97259, 97283, 97301, 97303, 97327, 97367, 97369, 97373, 97379, 97381, 97387, 97397]

private theorem segment36_4_eq : primesIn 97219 97419 = segment36_4 := by decide +kernel

private def segment36_5 : List ℕ := [97423, 97429, 97441, 97453, 97459, 97463, 97499, 97501, 97511, 97523, 97547, 97549, 97553, 97561, 97571, 97577, 97579, 97583, 97607, 97609, 97613]

private theorem segment36_5_eq : primesIn 97419 97619 = segment36_5 := by decide +kernel

private def segment36_6 : List ℕ := [97649, 97651, 97673, 97687, 97711, 97729, 97771, 97777, 97787, 97789, 97813]

private theorem segment36_6_eq : primesIn 97619 97819 = segment36_6 := by decide +kernel

private def segment36_7 : List ℕ := [97829, 97841, 97843, 97847, 97849, 97859, 97861, 97871, 97879, 97883, 97919, 97927, 97931, 97943, 97961, 97967, 97973, 97987, 98009, 98011, 98017]

private theorem segment36_7_eq : primesIn 97819 98019 = segment36_7 := by decide +kernel

private def segment36_8 : List ℕ := [98041, 98047, 98057, 98081, 98101, 98123, 98129, 98143, 98179, 98207, 98213]

private theorem segment36_8_eq : primesIn 98019 98219 = segment36_8 := by decide +kernel

private def segment36_9 : List ℕ := [98221, 98227, 98251, 98257, 98269, 98297, 98299, 98317, 98321, 98323, 98327, 98347, 98369, 98377, 98387, 98389, 98407, 98411]

private theorem segment36_9_eq : primesIn 98219 98419 = segment36_9 := by decide +kernel

private def segment36_10 : List ℕ := [98419, 98429, 98443, 98453, 98459, 98467, 98473, 98479, 98491, 98507, 98519, 98533, 98543, 98561, 98563, 98573, 98597]

private theorem segment36_10_eq : primesIn 98419 98619 = segment36_10 := by decide +kernel

private def segment36_11 : List ℕ := [98621, 98627, 98639, 98641, 98663, 98669, 98689, 98711, 98713, 98717, 98729, 98731, 98737, 98773, 98779, 98801, 98807, 98809]

private theorem segment36_11_eq : primesIn 98619 98819 = segment36_11 := by decide +kernel

private def segment36_12 : List ℕ := [98837, 98849, 98867, 98869, 98873, 98887, 98893, 98897, 98899, 98909, 98911, 98927, 98929, 98939, 98947, 98953, 98963, 98981, 98993, 98999, 99013, 99017]

private theorem segment36_12_eq : primesIn 98819 99019 = segment36_12 := by decide +kernel

private def segment36_13 : List ℕ := [99023, 99041, 99053, 99079, 99083, 99089, 99103, 99109, 99119, 99131, 99133, 99137, 99139, 99149, 99173, 99181, 99191]

private theorem segment36_13_eq : primesIn 99019 99219 = segment36_13 := by decide +kernel

private def segment36_14 : List ℕ := [99223, 99233, 99241, 99251, 99257, 99259, 99277, 99289, 99317, 99347, 99349]

private theorem segment36_14_eq : primesIn 99219 99367 = segment36_14 := by decide +kernel

private def primes36_14 : List ℕ := segment36_14

private theorem primes36_14_eq : primesIn 99219 99367 = primes36_14 :=
  segment36_14_eq

private def primes36_13 : List ℕ := segment36_13 ++ primes36_14

private theorem primes36_13_eq : primesIn 99019 99367 = primes36_13 := by
  unfold primes36_13
  exact primesIn_join_checked (a := 99019) (b := 99219) (c := 99367)
    (xs := segment36_13) (ys := primes36_14) (by decide) (by decide)
    segment36_13_eq primes36_14_eq

private def primes36_12 : List ℕ := segment36_12 ++ primes36_13

private theorem primes36_12_eq : primesIn 98819 99367 = primes36_12 := by
  unfold primes36_12
  exact primesIn_join_checked (a := 98819) (b := 99019) (c := 99367)
    (xs := segment36_12) (ys := primes36_13) (by decide) (by decide)
    segment36_12_eq primes36_13_eq

private def primes36_11 : List ℕ := segment36_11 ++ primes36_12

private theorem primes36_11_eq : primesIn 98619 99367 = primes36_11 := by
  unfold primes36_11
  exact primesIn_join_checked (a := 98619) (b := 98819) (c := 99367)
    (xs := segment36_11) (ys := primes36_12) (by decide) (by decide)
    segment36_11_eq primes36_12_eq

private def primes36_10 : List ℕ := segment36_10 ++ primes36_11

private theorem primes36_10_eq : primesIn 98419 99367 = primes36_10 := by
  unfold primes36_10
  exact primesIn_join_checked (a := 98419) (b := 98619) (c := 99367)
    (xs := segment36_10) (ys := primes36_11) (by decide) (by decide)
    segment36_10_eq primes36_11_eq

private def primes36_9 : List ℕ := segment36_9 ++ primes36_10

private theorem primes36_9_eq : primesIn 98219 99367 = primes36_9 := by
  unfold primes36_9
  exact primesIn_join_checked (a := 98219) (b := 98419) (c := 99367)
    (xs := segment36_9) (ys := primes36_10) (by decide) (by decide)
    segment36_9_eq primes36_10_eq

private def primes36_8 : List ℕ := segment36_8 ++ primes36_9

private theorem primes36_8_eq : primesIn 98019 99367 = primes36_8 := by
  unfold primes36_8
  exact primesIn_join_checked (a := 98019) (b := 98219) (c := 99367)
    (xs := segment36_8) (ys := primes36_9) (by decide) (by decide)
    segment36_8_eq primes36_9_eq

private def primes36_7 : List ℕ := segment36_7 ++ primes36_8

private theorem primes36_7_eq : primesIn 97819 99367 = primes36_7 := by
  unfold primes36_7
  exact primesIn_join_checked (a := 97819) (b := 98019) (c := 99367)
    (xs := segment36_7) (ys := primes36_8) (by decide) (by decide)
    segment36_7_eq primes36_8_eq

private def primes36_6 : List ℕ := segment36_6 ++ primes36_7

private theorem primes36_6_eq : primesIn 97619 99367 = primes36_6 := by
  unfold primes36_6
  exact primesIn_join_checked (a := 97619) (b := 97819) (c := 99367)
    (xs := segment36_6) (ys := primes36_7) (by decide) (by decide)
    segment36_6_eq primes36_7_eq

private def primes36_5 : List ℕ := segment36_5 ++ primes36_6

private theorem primes36_5_eq : primesIn 97419 99367 = primes36_5 := by
  unfold primes36_5
  exact primesIn_join_checked (a := 97419) (b := 97619) (c := 99367)
    (xs := segment36_5) (ys := primes36_6) (by decide) (by decide)
    segment36_5_eq primes36_6_eq

private def primes36_4 : List ℕ := segment36_4 ++ primes36_5

private theorem primes36_4_eq : primesIn 97219 99367 = primes36_4 := by
  unfold primes36_4
  exact primesIn_join_checked (a := 97219) (b := 97419) (c := 99367)
    (xs := segment36_4) (ys := primes36_5) (by decide) (by decide)
    segment36_4_eq primes36_5_eq

private def primes36_3 : List ℕ := segment36_3 ++ primes36_4

private theorem primes36_3_eq : primesIn 97019 99367 = primes36_3 := by
  unfold primes36_3
  exact primesIn_join_checked (a := 97019) (b := 97219) (c := 99367)
    (xs := segment36_3) (ys := primes36_4) (by decide) (by decide)
    segment36_3_eq primes36_4_eq

private def primes36_2 : List ℕ := segment36_2 ++ primes36_3

private theorem primes36_2_eq : primesIn 96819 99367 = primes36_2 := by
  unfold primes36_2
  exact primesIn_join_checked (a := 96819) (b := 97019) (c := 99367)
    (xs := segment36_2) (ys := primes36_3) (by decide) (by decide)
    segment36_2_eq primes36_3_eq

private def primes36_1 : List ℕ := segment36_1 ++ primes36_2

private theorem primes36_1_eq : primesIn 96619 99367 = primes36_1 := by
  unfold primes36_1
  exact primesIn_join_checked (a := 96619) (b := 96819) (c := 99367)
    (xs := segment36_1) (ys := primes36_2) (by decide) (by decide)
    segment36_1_eq primes36_2_eq

private def primes36_0 : List ℕ := segment36_0 ++ primes36_1

private theorem primes36_0_eq : primesIn 96419 99367 = primes36_0 := by
  unfold primes36_0
  exact primesIn_join_checked (a := 96419) (b := 96619) (c := 99367)
    (xs := segment36_0) (ys := primes36_1) (by decide) (by decide)
    segment36_0_eq primes36_1_eq

private def lengths36 : List ℕ := [1, 1, 9, 2, 2, 3, 1, 1, 3, 2, 11, 3, 3, 1, 2, 1, 2, 7, 1, 1, 2, 1, 2, 7, 1, 2, 1, 1, 2, 1, 7, 2, 1, 3, 3, 1, 8, 3, 2, 1, 1, 1, 1, 4, 1, 1, 9, 3, 1, 3, 1, 3, 3, 1, 1, 2, 1, 1, 4, 2, 1, 2, 4, 1, 4, 4, 6, 1, 1, 1, 2, 3, 1, 2, 2, 2, 1, 3, 3, 2, 3, 1, 1, 3, 6, 6, 1, 2, 3, 1, 1, 3, 3, 5, 3, 6, 1, 1, 1, 2]

theorem clusterBlock36 :
    VerifiedClusterBlock ⟨3400, 96419, some 96401⟩ ⟨3500, 99367, some 99349⟩ := by
  refine ⟨primes36_0, lengths36, primes36_0_eq, ?_, by decide +kernel⟩
  exact (encodedLengths_eq 3400 100 (by decide) (by decide +kernel)).trans (by decide +kernel)

private def segment37_0 : List ℕ := [99367, 99371, 99377, 99391, 99397, 99401, 99409, 99431, 99439, 99469, 99487, 99497, 99523, 99527, 99529, 99551, 99559, 99563]

private theorem segment37_0_eq : primesIn 99367 99567 = segment37_0 := by decide +kernel

private def segment37_1 : List ℕ := [99571, 99577, 99581, 99607, 99611, 99623, 99643, 99661, 99667, 99679, 99689, 99707, 99709, 99713, 99719, 99721, 99733, 99761]

private theorem segment37_1_eq : primesIn 99567 99767 = segment37_1 := by decide +kernel

private def segment37_2 : List ℕ := [99767, 99787, 99793, 99809, 99817, 99823, 99829, 99833, 99839, 99859, 99871, 99877, 99881, 99901, 99907, 99923, 99929, 99961]

private theorem segment37_2_eq : primesIn 99767 99967 = segment37_2 := by decide +kernel

private def segment37_3 : List ℕ := [99971, 99989, 99991, 100003, 100019, 100043, 100049, 100057, 100069, 100103, 100109, 100129, 100151, 100153]

private theorem segment37_3_eq : primesIn 99967 100167 = segment37_3 := by decide +kernel

private def segment37_4 : List ℕ := [100169, 100183, 100189, 100193, 100207, 100213, 100237, 100267, 100271, 100279, 100291, 100297, 100313, 100333, 100343, 100357, 100361, 100363]

private theorem segment37_4_eq : primesIn 100167 100367 = segment37_4 := by decide +kernel

private def segment37_5 : List ℕ := [100379, 100391, 100393, 100403, 100411, 100417, 100447, 100459, 100469, 100483, 100493, 100501, 100511, 100517, 100519, 100523, 100537, 100547, 100549, 100559]

private theorem segment37_5_eq : primesIn 100367 100567 = segment37_5 := by decide +kernel

private def segment37_6 : List ℕ := [100591, 100609, 100613, 100621, 100649, 100669, 100673, 100693, 100699, 100703, 100733, 100741, 100747]

private theorem segment37_6_eq : primesIn 100567 100767 = segment37_6 := by decide +kernel

private def segment37_7 : List ℕ := [100769, 100787, 100799, 100801, 100811, 100823, 100829, 100847, 100853, 100907, 100913, 100927, 100931, 100937, 100943, 100957]

private theorem segment37_7_eq : primesIn 100767 100967 = segment37_7 := by decide +kernel

private def segment37_8 : List ℕ := [100981, 100987, 100999, 101009, 101021, 101027, 101051, 101063, 101081, 101089, 101107, 101111, 101113, 101117, 101119, 101141, 101149, 101159, 101161]

private theorem segment37_8_eq : primesIn 100967 101167 = segment37_8 := by decide +kernel

private def segment37_9 : List ℕ := [101173, 101183, 101197, 101203, 101207, 101209, 101221, 101267, 101273, 101279, 101281, 101287, 101293, 101323, 101333, 101341, 101347, 101359, 101363]

private theorem segment37_9_eq : primesIn 101167 101367 = segment37_9 := by decide +kernel

private def segment37_10 : List ℕ := [101377, 101383, 101399, 101411, 101419, 101429, 101449, 101467, 101477, 101483, 101489, 101501, 101503, 101513, 101527, 101531, 101533, 101537, 101561]

private theorem segment37_10_eq : primesIn 101367 101567 = segment37_10 := by decide +kernel

private def segment37_11 : List ℕ := [101573, 101581, 101599, 101603, 101611, 101627, 101641, 101653, 101663, 101681, 101693, 101701, 101719, 101723, 101737, 101741, 101747, 101749]

private theorem segment37_11_eq : primesIn 101567 101767 = segment37_11 := by decide +kernel

private def segment37_12 : List ℕ := [101771, 101789, 101797, 101807, 101833, 101837, 101839, 101863, 101869, 101873, 101879, 101891, 101917, 101921, 101929, 101939, 101957, 101963]

private theorem segment37_12_eq : primesIn 101767 101967 = segment37_12 := by decide +kernel

private def segment37_13 : List ℕ := [101977, 101987, 101999, 102001, 102013, 102019, 102023, 102031]

private theorem segment37_13_eq : primesIn 101967 102043 = segment37_13 := by decide +kernel

private def primes37_13 : List ℕ := segment37_13

private theorem primes37_13_eq : primesIn 101967 102043 = primes37_13 :=
  segment37_13_eq

private def primes37_12 : List ℕ := segment37_12 ++ primes37_13

private theorem primes37_12_eq : primesIn 101767 102043 = primes37_12 := by
  unfold primes37_12
  exact primesIn_join_checked (a := 101767) (b := 101967) (c := 102043)
    (xs := segment37_12) (ys := primes37_13) (by decide) (by decide)
    segment37_12_eq primes37_13_eq

private def primes37_11 : List ℕ := segment37_11 ++ primes37_12

private theorem primes37_11_eq : primesIn 101567 102043 = primes37_11 := by
  unfold primes37_11
  exact primesIn_join_checked (a := 101567) (b := 101767) (c := 102043)
    (xs := segment37_11) (ys := primes37_12) (by decide) (by decide)
    segment37_11_eq primes37_12_eq

private def primes37_10 : List ℕ := segment37_10 ++ primes37_11

private theorem primes37_10_eq : primesIn 101367 102043 = primes37_10 := by
  unfold primes37_10
  exact primesIn_join_checked (a := 101367) (b := 101567) (c := 102043)
    (xs := segment37_10) (ys := primes37_11) (by decide) (by decide)
    segment37_10_eq primes37_11_eq

private def primes37_9 : List ℕ := segment37_9 ++ primes37_10

private theorem primes37_9_eq : primesIn 101167 102043 = primes37_9 := by
  unfold primes37_9
  exact primesIn_join_checked (a := 101167) (b := 101367) (c := 102043)
    (xs := segment37_9) (ys := primes37_10) (by decide) (by decide)
    segment37_9_eq primes37_10_eq

private def primes37_8 : List ℕ := segment37_8 ++ primes37_9

private theorem primes37_8_eq : primesIn 100967 102043 = primes37_8 := by
  unfold primes37_8
  exact primesIn_join_checked (a := 100967) (b := 101167) (c := 102043)
    (xs := segment37_8) (ys := primes37_9) (by decide) (by decide)
    segment37_8_eq primes37_9_eq

private def primes37_7 : List ℕ := segment37_7 ++ primes37_8

private theorem primes37_7_eq : primesIn 100767 102043 = primes37_7 := by
  unfold primes37_7
  exact primesIn_join_checked (a := 100767) (b := 100967) (c := 102043)
    (xs := segment37_7) (ys := primes37_8) (by decide) (by decide)
    segment37_7_eq primes37_8_eq

private def primes37_6 : List ℕ := segment37_6 ++ primes37_7

private theorem primes37_6_eq : primesIn 100567 102043 = primes37_6 := by
  unfold primes37_6
  exact primesIn_join_checked (a := 100567) (b := 100767) (c := 102043)
    (xs := segment37_6) (ys := primes37_7) (by decide) (by decide)
    segment37_6_eq primes37_7_eq

private def primes37_5 : List ℕ := segment37_5 ++ primes37_6

private theorem primes37_5_eq : primesIn 100367 102043 = primes37_5 := by
  unfold primes37_5
  exact primesIn_join_checked (a := 100367) (b := 100567) (c := 102043)
    (xs := segment37_5) (ys := primes37_6) (by decide) (by decide)
    segment37_5_eq primes37_6_eq

private def primes37_4 : List ℕ := segment37_4 ++ primes37_5

private theorem primes37_4_eq : primesIn 100167 102043 = primes37_4 := by
  unfold primes37_4
  exact primesIn_join_checked (a := 100167) (b := 100367) (c := 102043)
    (xs := segment37_4) (ys := primes37_5) (by decide) (by decide)
    segment37_4_eq primes37_5_eq

private def primes37_3 : List ℕ := segment37_3 ++ primes37_4

private theorem primes37_3_eq : primesIn 99967 102043 = primes37_3 := by
  unfold primes37_3
  exact primesIn_join_checked (a := 99967) (b := 100167) (c := 102043)
    (xs := segment37_3) (ys := primes37_4) (by decide) (by decide)
    segment37_3_eq primes37_4_eq

private def primes37_2 : List ℕ := segment37_2 ++ primes37_3

private theorem primes37_2_eq : primesIn 99767 102043 = primes37_2 := by
  unfold primes37_2
  exact primesIn_join_checked (a := 99767) (b := 99967) (c := 102043)
    (xs := segment37_2) (ys := primes37_3) (by decide) (by decide)
    segment37_2_eq primes37_3_eq

private def primes37_1 : List ℕ := segment37_1 ++ primes37_2

private theorem primes37_1_eq : primesIn 99567 102043 = primes37_1 := by
  unfold primes37_1
  exact primesIn_join_checked (a := 99567) (b := 99767) (c := 102043)
    (xs := segment37_1) (ys := primes37_2) (by decide) (by decide)
    segment37_1_eq primes37_2_eq

private def primes37_0 : List ℕ := segment37_0 ++ primes37_1

private theorem primes37_0_eq : primesIn 99367 102043 = primes37_0 := by
  unfold primes37_0
  exact primesIn_join_checked (a := 99367) (b := 99567) (c := 102043)
    (xs := segment37_0) (ys := primes37_1) (by decide) (by decide)
    segment37_0_eq primes37_1_eq

private def lengths37 : List ℕ := [3, 4, 2, 1, 2, 3, 6, 2, 1, 1, 2, 2, 5, 1, 2, 2, 6, 1, 3, 2, 2, 2, 2, 1, 1, 3, 1, 2, 1, 2, 1, 3, 2, 1, 3, 2, 1, 2, 3, 1, 5, 1, 2, 7, 4, 1, 3, 1, 2, 3, 3, 1, 1, 3, 2, 2, 2, 4, 1, 2, 2, 2, 1, 1, 2, 5, 4, 2, 4, 1, 6, 4, 2, 2, 1, 3, 1, 4, 3, 4, 1, 2, 3, 1, 1, 2, 1, 2, 2, 4, 1, 3, 3, 4, 1, 4, 2, 2, 2, 4]

theorem clusterBlock37 :
    VerifiedClusterBlock ⟨3500, 99367, some 99349⟩ ⟨3600, 102043, some 102031⟩ := by
  refine ⟨primes37_0, lengths37, primes37_0_eq, ?_, by decide +kernel⟩
  exact (encodedLengths_eq 3500 100 (by decide) (by decide +kernel)).trans (by decide +kernel)

private def segment38_0 : List ℕ := [102043, 102059, 102061, 102071, 102077, 102079, 102101, 102103, 102107, 102121, 102139, 102149, 102161, 102181, 102191, 102197, 102199, 102203, 102217, 102229, 102233, 102241]

private theorem segment38_0_eq : primesIn 102043 102243 = segment38_0 := by decide +kernel

private def segment38_1 : List ℕ := [102251, 102253, 102259, 102293, 102299, 102301, 102317, 102329, 102337, 102359, 102367, 102397, 102407, 102409, 102433, 102437]

private theorem segment38_1_eq : primesIn 102243 102443 = segment38_1 := by decide +kernel

private def segment38_2 : List ℕ := [102451, 102461, 102481, 102497, 102499, 102503, 102523, 102533, 102539, 102547, 102551, 102559, 102563, 102587, 102593, 102607, 102611]

private theorem segment38_2_eq : primesIn 102443 102643 = segment38_2 := by decide +kernel

private def segment38_3 : List ℕ := [102643, 102647, 102653, 102667, 102673, 102677, 102679, 102701, 102761, 102763, 102769, 102793, 102797, 102811, 102829, 102841]

private theorem segment38_3_eq : primesIn 102643 102843 = segment38_3 := by decide +kernel

private def segment38_4 : List ℕ := [102859, 102871, 102877, 102881, 102911, 102913, 102929, 102931, 102953, 102967, 102983, 103001, 103007]

private theorem segment38_4_eq : primesIn 102843 103043 = segment38_4 := by decide +kernel

private def segment38_5 : List ℕ := [103043, 103049, 103067, 103069, 103079, 103087, 103091, 103093, 103099, 103123, 103141, 103171, 103177, 103183, 103217, 103231, 103237]

private theorem segment38_5_eq : primesIn 103043 103243 = segment38_5 := by decide +kernel

private def segment38_6 : List ℕ := [103289, 103291, 103307, 103319, 103333, 103349, 103357, 103387, 103391, 103393, 103399, 103409, 103421, 103423]

private theorem segment38_6_eq : primesIn 103243 103443 = segment38_6 := by decide +kernel

private def segment38_7 : List ℕ := [103451, 103457, 103471, 103483, 103511, 103529, 103549, 103553, 103561, 103567, 103573, 103577, 103583, 103591, 103613, 103619]

private theorem segment38_7_eq : primesIn 103443 103643 = segment38_7 := by decide +kernel

private def segment38_8 : List ℕ := [103643, 103651, 103657, 103669, 103681, 103687, 103699, 103703, 103723, 103769, 103787, 103801, 103811, 103813, 103837, 103841]

private theorem segment38_8_eq : primesIn 103643 103843 = segment38_8 := by decide +kernel

private def segment38_9 : List ℕ := [103843, 103867, 103889, 103903, 103913, 103919, 103951, 103963, 103967, 103969, 103979, 103981, 103991, 103993, 103997, 104003, 104009, 104021, 104033]

private theorem segment38_9_eq : primesIn 103843 104043 = segment38_9 := by decide +kernel

private def segment38_10 : List ℕ := [104047, 104053, 104059, 104087, 104089, 104107, 104113, 104119, 104123, 104147, 104149, 104161, 104173, 104179, 104183, 104207, 104231, 104233, 104239]

private theorem segment38_10_eq : primesIn 104043 104243 = segment38_10 := by decide +kernel

private def segment38_11 : List ℕ := [104243, 104281, 104287, 104297, 104309, 104311, 104323, 104327, 104347, 104369, 104381, 104383, 104393, 104399, 104417]

private theorem segment38_11_eq : primesIn 104243 104443 = segment38_11 := by decide +kernel

private def segment38_12 : List ℕ := [104459, 104471, 104473, 104479, 104491, 104513, 104527, 104537, 104543, 104549, 104551, 104561, 104579, 104593, 104597, 104623, 104639]

private theorem segment38_12_eq : primesIn 104443 104643 = segment38_12 := by decide +kernel

private def segment38_13 : List ℕ := [104651, 104659, 104677, 104681, 104683, 104693, 104701, 104707, 104711, 104717, 104723, 104729]

private theorem segment38_13_eq : primesIn 104643 104743 = segment38_13 := by decide +kernel

private def primes38_13 : List ℕ := segment38_13

private theorem primes38_13_eq : primesIn 104643 104743 = primes38_13 :=
  segment38_13_eq

private def primes38_12 : List ℕ := segment38_12 ++ primes38_13

private theorem primes38_12_eq : primesIn 104443 104743 = primes38_12 := by
  unfold primes38_12
  exact primesIn_join_checked (a := 104443) (b := 104643) (c := 104743)
    (xs := segment38_12) (ys := primes38_13) (by decide) (by decide)
    segment38_12_eq primes38_13_eq

private def primes38_11 : List ℕ := segment38_11 ++ primes38_12

private theorem primes38_11_eq : primesIn 104243 104743 = primes38_11 := by
  unfold primes38_11
  exact primesIn_join_checked (a := 104243) (b := 104443) (c := 104743)
    (xs := segment38_11) (ys := primes38_12) (by decide) (by decide)
    segment38_11_eq primes38_12_eq

private def primes38_10 : List ℕ := segment38_10 ++ primes38_11

private theorem primes38_10_eq : primesIn 104043 104743 = primes38_10 := by
  unfold primes38_10
  exact primesIn_join_checked (a := 104043) (b := 104243) (c := 104743)
    (xs := segment38_10) (ys := primes38_11) (by decide) (by decide)
    segment38_10_eq primes38_11_eq

private def primes38_9 : List ℕ := segment38_9 ++ primes38_10

private theorem primes38_9_eq : primesIn 103843 104743 = primes38_9 := by
  unfold primes38_9
  exact primesIn_join_checked (a := 103843) (b := 104043) (c := 104743)
    (xs := segment38_9) (ys := primes38_10) (by decide) (by decide)
    segment38_9_eq primes38_10_eq

private def primes38_8 : List ℕ := segment38_8 ++ primes38_9

private theorem primes38_8_eq : primesIn 103643 104743 = primes38_8 := by
  unfold primes38_8
  exact primesIn_join_checked (a := 103643) (b := 103843) (c := 104743)
    (xs := segment38_8) (ys := primes38_9) (by decide) (by decide)
    segment38_8_eq primes38_9_eq

private def primes38_7 : List ℕ := segment38_7 ++ primes38_8

private theorem primes38_7_eq : primesIn 103443 104743 = primes38_7 := by
  unfold primes38_7
  exact primesIn_join_checked (a := 103443) (b := 103643) (c := 104743)
    (xs := segment38_7) (ys := primes38_8) (by decide) (by decide)
    segment38_7_eq primes38_8_eq

private def primes38_6 : List ℕ := segment38_6 ++ primes38_7

private theorem primes38_6_eq : primesIn 103243 104743 = primes38_6 := by
  unfold primes38_6
  exact primesIn_join_checked (a := 103243) (b := 103443) (c := 104743)
    (xs := segment38_6) (ys := primes38_7) (by decide) (by decide)
    segment38_6_eq primes38_7_eq

private def primes38_5 : List ℕ := segment38_5 ++ primes38_6

private theorem primes38_5_eq : primesIn 103043 104743 = primes38_5 := by
  unfold primes38_5
  exact primesIn_join_checked (a := 103043) (b := 103243) (c := 104743)
    (xs := segment38_5) (ys := primes38_6) (by decide) (by decide)
    segment38_5_eq primes38_6_eq

private def primes38_4 : List ℕ := segment38_4 ++ primes38_5

private theorem primes38_4_eq : primesIn 102843 104743 = primes38_4 := by
  unfold primes38_4
  exact primesIn_join_checked (a := 102843) (b := 103043) (c := 104743)
    (xs := segment38_4) (ys := primes38_5) (by decide) (by decide)
    segment38_4_eq primes38_5_eq

private def primes38_3 : List ℕ := segment38_3 ++ primes38_4

private theorem primes38_3_eq : primesIn 102643 104743 = primes38_3 := by
  unfold primes38_3
  exact primesIn_join_checked (a := 102643) (b := 102843) (c := 104743)
    (xs := segment38_3) (ys := primes38_4) (by decide) (by decide)
    segment38_3_eq primes38_4_eq

private def primes38_2 : List ℕ := segment38_2 ++ primes38_3

private theorem primes38_2_eq : primesIn 102443 104743 = primes38_2 := by
  unfold primes38_2
  exact primesIn_join_checked (a := 102443) (b := 102643) (c := 104743)
    (xs := segment38_2) (ys := primes38_3) (by decide) (by decide)
    segment38_2_eq primes38_3_eq

private def primes38_1 : List ℕ := segment38_1 ++ primes38_2

private theorem primes38_1_eq : primesIn 102243 104743 = primes38_1 := by
  unfold primes38_1
  exact primesIn_join_checked (a := 102243) (b := 102443) (c := 104743)
    (xs := segment38_1) (ys := primes38_2) (by decide) (by decide)
    segment38_1_eq primes38_2_eq

private def primes38_0 : List ℕ := segment38_0 ++ primes38_1

private theorem primes38_0_eq : primesIn 102043 104743 = primes38_0 := by
  unfold primes38_0
  exact primesIn_join_checked (a := 102043) (b := 102243) (c := 104743)
    (xs := segment38_0) (ys := primes38_1) (by decide) (by decide)
    segment38_0_eq primes38_1_eq

private def lengths38 : List ℕ := [1, 5, 3, 1, 2, 1, 5, 1, 6, 3, 1, 2, 2, 3, 2, 2, 1, 3, 7, 2, 2, 3, 4, 1, 3, 2, 1, 1, 1, 1, 3, 2, 2, 1, 1, 1, 2, 2, 7, 1, 1, 3, 1, 2, 2, 1, 1, 1, 2, 5, 2, 2, 1, 1, 1, 1, 8, 2, 3, 1, 2, 2, 1, 1, 1, 3, 3, 1, 1, 3, 1, 10, 1, 1, 3, 2, 4, 2, 1, 3, 1, 4, 3, 2, 2, 1, 1, 4, 1, 1, 3, 1, 1, 6, 1, 2, 1, 1, 2, 10]

theorem clusterBlock38 :
    VerifiedClusterBlock ⟨3600, 102043, some 102031⟩ ⟨3700, 104743, some 104729⟩ := by
  refine ⟨primes38_0, lengths38, primes38_0_eq, ?_, by decide +kernel⟩
  exact (encodedLengths_eq 3600 100 (by decide) (by decide +kernel)).trans (by decide +kernel)

private def segment39_0 : List ℕ := [104743, 104759, 104761, 104773, 104779, 104789, 104801, 104803, 104827, 104831, 104849, 104851, 104869, 104879, 104891, 104911, 104917, 104933]

private theorem segment39_0_eq : primesIn 104743 104943 = segment39_0 := by decide +kernel

private def segment39_1 : List ℕ := [104947, 104953, 104959, 104971, 104987, 104999, 105019, 105023, 105031, 105037, 105071, 105097, 105107, 105137]

private theorem segment39_1_eq : primesIn 104943 105143 = segment39_1 := by decide +kernel

private def segment39_2 : List ℕ := [105143, 105167, 105173, 105199, 105211, 105227, 105229, 105239, 105251, 105253, 105263, 105269, 105277, 105319, 105323, 105331, 105337, 105341]

private theorem segment39_2_eq : primesIn 105143 105343 = segment39_2 := by decide +kernel

private def segment39_3 : List ℕ := [105359, 105361, 105367, 105373, 105379, 105389, 105397, 105401, 105407, 105437, 105449, 105467, 105491, 105499, 105503, 105509, 105517, 105527, 105529, 105533, 105541]

private theorem segment39_3_eq : primesIn 105343 105543 = segment39_3 := by decide +kernel

private def segment39_4 : List ℕ := [105557, 105563, 105601, 105607, 105613, 105619, 105649, 105653, 105667, 105673, 105683, 105691, 105701, 105727, 105733]

private theorem segment39_4_eq : primesIn 105543 105743 = segment39_4 := by decide +kernel

private def segment39_5 : List ℕ := [105751, 105761, 105767, 105769, 105817, 105829, 105863, 105871, 105883, 105899, 105907, 105913, 105929]

private theorem segment39_5_eq : primesIn 105743 105943 = segment39_5 := by decide +kernel

private def segment39_6 : List ℕ := [105943, 105953, 105967, 105971, 105977, 105983, 105997, 106013, 106019, 106031, 106033, 106087, 106103, 106109, 106121, 106123, 106129]

private theorem segment39_6_eq : primesIn 105943 106143 = segment39_6 := by decide +kernel

private def segment39_7 : List ℕ := [106163, 106181, 106187, 106189, 106207, 106213, 106217, 106219, 106243, 106261, 106273, 106277, 106279, 106291, 106297, 106303, 106307, 106319, 106321, 106331]

private theorem segment39_7_eq : primesIn 106143 106343 = segment39_7 := by decide +kernel

private def segment39_8 : List ℕ := [106349, 106357, 106363, 106367, 106373, 106391, 106397, 106411, 106417, 106427, 106433, 106441, 106451, 106453, 106487, 106501, 106531, 106537, 106541]

private theorem segment39_8_eq : primesIn 106343 106543 = segment39_8 := by decide +kernel

private def segment39_9 : List ℕ := [106543, 106591, 106619, 106621, 106627, 106637, 106649, 106657, 106661, 106663, 106669, 106681, 106693, 106699, 106703, 106721, 106727, 106739]

private theorem segment39_9_eq : primesIn 106543 106743 = segment39_9 := by decide +kernel

private def segment39_10 : List ℕ := [106747, 106751, 106753, 106759, 106781, 106783, 106787, 106801, 106823, 106853, 106859, 106861, 106867, 106871, 106877, 106903, 106907, 106921, 106937]

private theorem segment39_10_eq : primesIn 106743 106943 = segment39_10 := by decide +kernel

private def segment39_11 : List ℕ := [106949, 106957, 106961, 106963, 106979, 106993, 107021, 107033, 107053, 107057, 107069, 107071, 107077, 107089, 107099, 107101, 107119, 107123, 107137]

private theorem segment39_11_eq : primesIn 106943 107143 = segment39_11 := by decide +kernel

private def segment39_12 : List ℕ := [107171, 107183, 107197, 107201, 107209, 107227, 107243, 107251, 107269, 107273, 107279, 107309, 107323, 107339]

private theorem segment39_12_eq : primesIn 107143 107343 = segment39_12 := by decide +kernel

private def segment39_13 : List ℕ := [107347, 107351, 107357, 107377, 107441, 107449, 107453, 107467, 107473, 107507, 107509]

private theorem segment39_13_eq : primesIn 107343 107543 = segment39_13 := by decide +kernel

private def segment39_14 : List ℕ := []

private theorem segment39_14_eq : primesIn 107543 107563 = segment39_14 := by decide +kernel

private def primes39_14 : List ℕ := segment39_14

private theorem primes39_14_eq : primesIn 107543 107563 = primes39_14 :=
  segment39_14_eq

private def primes39_13 : List ℕ := segment39_13 ++ primes39_14

private theorem primes39_13_eq : primesIn 107343 107563 = primes39_13 := by
  unfold primes39_13
  exact primesIn_join_checked (a := 107343) (b := 107543) (c := 107563)
    (xs := segment39_13) (ys := primes39_14) (by decide) (by decide)
    segment39_13_eq primes39_14_eq

private def primes39_12 : List ℕ := segment39_12 ++ primes39_13

private theorem primes39_12_eq : primesIn 107143 107563 = primes39_12 := by
  unfold primes39_12
  exact primesIn_join_checked (a := 107143) (b := 107343) (c := 107563)
    (xs := segment39_12) (ys := primes39_13) (by decide) (by decide)
    segment39_12_eq primes39_13_eq

private def primes39_11 : List ℕ := segment39_11 ++ primes39_12

private theorem primes39_11_eq : primesIn 106943 107563 = primes39_11 := by
  unfold primes39_11
  exact primesIn_join_checked (a := 106943) (b := 107143) (c := 107563)
    (xs := segment39_11) (ys := primes39_12) (by decide) (by decide)
    segment39_11_eq primes39_12_eq

private def primes39_10 : List ℕ := segment39_10 ++ primes39_11

private theorem primes39_10_eq : primesIn 106743 107563 = primes39_10 := by
  unfold primes39_10
  exact primesIn_join_checked (a := 106743) (b := 106943) (c := 107563)
    (xs := segment39_10) (ys := primes39_11) (by decide) (by decide)
    segment39_10_eq primes39_11_eq

private def primes39_9 : List ℕ := segment39_9 ++ primes39_10

private theorem primes39_9_eq : primesIn 106543 107563 = primes39_9 := by
  unfold primes39_9
  exact primesIn_join_checked (a := 106543) (b := 106743) (c := 107563)
    (xs := segment39_9) (ys := primes39_10) (by decide) (by decide)
    segment39_9_eq primes39_10_eq

private def primes39_8 : List ℕ := segment39_8 ++ primes39_9

private theorem primes39_8_eq : primesIn 106343 107563 = primes39_8 := by
  unfold primes39_8
  exact primesIn_join_checked (a := 106343) (b := 106543) (c := 107563)
    (xs := segment39_8) (ys := primes39_9) (by decide) (by decide)
    segment39_8_eq primes39_9_eq

private def primes39_7 : List ℕ := segment39_7 ++ primes39_8

private theorem primes39_7_eq : primesIn 106143 107563 = primes39_7 := by
  unfold primes39_7
  exact primesIn_join_checked (a := 106143) (b := 106343) (c := 107563)
    (xs := segment39_7) (ys := primes39_8) (by decide) (by decide)
    segment39_7_eq primes39_8_eq

private def primes39_6 : List ℕ := segment39_6 ++ primes39_7

private theorem primes39_6_eq : primesIn 105943 107563 = primes39_6 := by
  unfold primes39_6
  exact primesIn_join_checked (a := 105943) (b := 106143) (c := 107563)
    (xs := segment39_6) (ys := primes39_7) (by decide) (by decide)
    segment39_6_eq primes39_7_eq

private def primes39_5 : List ℕ := segment39_5 ++ primes39_6

private theorem primes39_5_eq : primesIn 105743 107563 = primes39_5 := by
  unfold primes39_5
  exact primesIn_join_checked (a := 105743) (b := 105943) (c := 107563)
    (xs := segment39_5) (ys := primes39_6) (by decide) (by decide)
    segment39_5_eq primes39_6_eq

private def primes39_4 : List ℕ := segment39_4 ++ primes39_5

private theorem primes39_4_eq : primesIn 105543 107563 = primes39_4 := by
  unfold primes39_4
  exact primesIn_join_checked (a := 105543) (b := 105743) (c := 107563)
    (xs := segment39_4) (ys := primes39_5) (by decide) (by decide)
    segment39_4_eq primes39_5_eq

private def primes39_3 : List ℕ := segment39_3 ++ primes39_4

private theorem primes39_3_eq : primesIn 105343 107563 = primes39_3 := by
  unfold primes39_3
  exact primesIn_join_checked (a := 105343) (b := 105543) (c := 107563)
    (xs := segment39_3) (ys := primes39_4) (by decide) (by decide)
    segment39_3_eq primes39_4_eq

private def primes39_2 : List ℕ := segment39_2 ++ primes39_3

private theorem primes39_2_eq : primesIn 105143 107563 = primes39_2 := by
  unfold primes39_2
  exact primesIn_join_checked (a := 105143) (b := 105343) (c := 107563)
    (xs := segment39_2) (ys := primes39_3) (by decide) (by decide)
    segment39_2_eq primes39_3_eq

private def primes39_1 : List ℕ := segment39_1 ++ primes39_2

private theorem primes39_1_eq : primesIn 104943 107563 = primes39_1 := by
  unfold primes39_1
  exact primesIn_join_checked (a := 104943) (b := 105143) (c := 107563)
    (xs := segment39_1) (ys := primes39_2) (by decide) (by decide)
    segment39_1_eq primes39_2_eq

private def primes39_0 : List ℕ := segment39_0 ++ primes39_1

private theorem primes39_0_eq : primesIn 104743 107563 = primes39_0 := by
  unfold primes39_0
  exact primesIn_join_checked (a := 104743) (b := 104943) (c := 107563)
    (xs := segment39_0) (ys := primes39_1) (by decide) (by decide)
    segment39_0_eq primes39_1_eq

private def lengths39 : List ℕ := [1, 2, 3, 2, 2, 2, 2, 1, 2, 1, 3, 1, 1, 1, 4, 1, 2, 2, 2, 1, 1, 3, 5, 5, 9, 1, 1, 1, 9, 2, 4, 2, 5, 2, 4, 1, 1, 2, 1, 3, 1, 2, 4, 1, 2, 2, 1, 2, 3, 1, 3, 4, 1, 1, 3, 4, 3, 5, 2, 7, 1, 1, 4, 1, 4, 5, 1, 3, 2, 5, 3, 1, 1, 6, 2, 1, 1, 4, 1, 1, 1, 1, 2, 3, 3, 2, 1, 1, 1, 3, 1, 2, 3, 1, 1, 4, 1, 3, 2, 2]

theorem clusterBlock39 :
    VerifiedClusterBlock ⟨3700, 104743, some 104729⟩ ⟨3800, 107563, some 107509⟩ := by
  refine ⟨primes39_0, lengths39, primes39_0_eq, ?_, by decide +kernel⟩
  exact (encodedLengths_eq 3700 100 (by decide) (by decide +kernel)).trans (by decide +kernel)
