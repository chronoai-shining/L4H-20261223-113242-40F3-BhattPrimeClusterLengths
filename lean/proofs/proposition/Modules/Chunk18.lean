import Blocks

private def segment90_0 : List ℕ := [245963, 245977, 245981, 245983, 245989, 246011, 246017, 246049, 246073, 246097, 246119, 246121, 246131, 246133, 246151]

private theorem segment90_0_eq : primesIn 245963 246163 = segment90_0 := by decide +kernel

private def segment90_1 : List ℕ := [246167, 246173, 246187, 246193, 246203, 246209, 246217, 246223, 246241, 246247, 246251, 246271, 246277, 246289, 246317, 246319, 246329, 246343, 246349, 246361]

private theorem segment90_1_eq : primesIn 246163 246363 = segment90_1 := by decide +kernel

private def segment90_2 : List ℕ := [246371, 246391, 246403, 246439, 246469, 246473, 246497, 246509, 246511, 246523, 246527, 246539, 246557]

private theorem segment90_2_eq : primesIn 246363 246563 = segment90_2 := by decide +kernel

private def segment90_3 : List ℕ := [246569, 246577, 246599, 246607, 246611, 246613, 246637, 246641, 246643, 246661, 246683, 246689, 246707, 246709, 246713, 246731, 246739]

private theorem segment90_3_eq : primesIn 246563 246763 = segment90_3 := by decide +kernel

private def segment90_4 : List ℕ := [246769, 246773, 246781, 246787, 246793, 246803, 246809, 246811, 246817, 246833, 246839, 246889, 246899, 246907, 246913, 246919, 246923, 246929, 246931, 246937, 246941, 246947]

private theorem segment90_4_eq : primesIn 246763 246963 = segment90_4 := by decide +kernel

private def segment90_5 : List ℕ := [246971, 246979, 247001, 247007, 247031, 247067, 247069, 247073, 247087, 247099, 247141]

private theorem segment90_5_eq : primesIn 246963 247163 = segment90_5 := by decide +kernel

private def segment90_6 : List ℕ := [247183, 247193, 247201, 247223, 247229, 247241, 247249, 247259, 247279, 247301, 247309, 247337, 247339, 247343]

private theorem segment90_6_eq : primesIn 247163 247363 = segment90_6 := by decide +kernel

private def segment90_7 : List ℕ := [247363, 247369, 247381, 247391, 247393, 247409, 247421, 247433, 247439, 247451, 247463, 247501, 247519, 247529, 247531, 247547, 247553]

private theorem segment90_7_eq : primesIn 247363 247563 = segment90_7 := by decide +kernel

private def segment90_8 : List ℕ := [247579, 247591, 247601, 247603, 247607, 247609, 247613, 247633, 247649, 247651, 247691, 247693, 247697, 247711, 247717, 247729, 247739, 247759]

private theorem segment90_8_eq : primesIn 247563 247763 = segment90_8 := by decide +kernel

private def segment90_9 : List ℕ := [247769, 247771, 247781, 247799, 247811, 247813, 247829, 247847, 247853, 247873, 247879, 247889, 247901, 247913, 247939, 247943, 247957]

private theorem segment90_9_eq : primesIn 247763 247963 = segment90_9 := by decide +kernel

private def segment90_10 : List ℕ := [247991, 247993, 247997, 247999, 248021, 248033, 248041, 248051, 248057, 248063, 248071, 248077, 248089, 248099, 248117, 248119, 248137, 248141, 248161]

private theorem segment90_10_eq : primesIn 247963 248163 = segment90_10 := by decide +kernel

private def segment90_11 : List ℕ := [248167, 248177, 248179, 248189, 248201, 248203, 248231, 248243, 248257, 248267, 248291, 248293, 248299, 248309, 248317, 248323, 248351, 248357]

private theorem segment90_11_eq : primesIn 248163 248363 = segment90_11 := by decide +kernel

private def segment90_12 : List ℕ := [248371, 248389, 248401, 248407, 248431, 248441, 248447, 248461, 248473, 248477, 248483, 248509, 248533, 248537, 248543]

private theorem segment90_12_eq : primesIn 248363 248563 = segment90_12 := by decide +kernel

private def segment90_13 : List ℕ := [248569, 248579, 248587, 248593, 248597, 248609, 248621, 248627, 248639, 248641]

private theorem segment90_13_eq : primesIn 248563 248657 = segment90_13 := by decide +kernel

private def primes90_13 : List ℕ := segment90_13

private theorem primes90_13_eq : primesIn 248563 248657 = primes90_13 :=
  segment90_13_eq

private def primes90_12 : List ℕ := segment90_12 ++ primes90_13

private theorem primes90_12_eq : primesIn 248363 248657 = primes90_12 := by
  unfold primes90_12
  exact primesIn_join_checked (a := 248363) (b := 248563) (c := 248657)
    (xs := segment90_12) (ys := primes90_13) (by decide) (by decide)
    segment90_12_eq primes90_13_eq

private def primes90_11 : List ℕ := segment90_11 ++ primes90_12

private theorem primes90_11_eq : primesIn 248163 248657 = primes90_11 := by
  unfold primes90_11
  exact primesIn_join_checked (a := 248163) (b := 248363) (c := 248657)
    (xs := segment90_11) (ys := primes90_12) (by decide) (by decide)
    segment90_11_eq primes90_12_eq

private def primes90_10 : List ℕ := segment90_10 ++ primes90_11

private theorem primes90_10_eq : primesIn 247963 248657 = primes90_10 := by
  unfold primes90_10
  exact primesIn_join_checked (a := 247963) (b := 248163) (c := 248657)
    (xs := segment90_10) (ys := primes90_11) (by decide) (by decide)
    segment90_10_eq primes90_11_eq

private def primes90_9 : List ℕ := segment90_9 ++ primes90_10

private theorem primes90_9_eq : primesIn 247763 248657 = primes90_9 := by
  unfold primes90_9
  exact primesIn_join_checked (a := 247763) (b := 247963) (c := 248657)
    (xs := segment90_9) (ys := primes90_10) (by decide) (by decide)
    segment90_9_eq primes90_10_eq

private def primes90_8 : List ℕ := segment90_8 ++ primes90_9

private theorem primes90_8_eq : primesIn 247563 248657 = primes90_8 := by
  unfold primes90_8
  exact primesIn_join_checked (a := 247563) (b := 247763) (c := 248657)
    (xs := segment90_8) (ys := primes90_9) (by decide) (by decide)
    segment90_8_eq primes90_9_eq

private def primes90_7 : List ℕ := segment90_7 ++ primes90_8

private theorem primes90_7_eq : primesIn 247363 248657 = primes90_7 := by
  unfold primes90_7
  exact primesIn_join_checked (a := 247363) (b := 247563) (c := 248657)
    (xs := segment90_7) (ys := primes90_8) (by decide) (by decide)
    segment90_7_eq primes90_8_eq

private def primes90_6 : List ℕ := segment90_6 ++ primes90_7

private theorem primes90_6_eq : primesIn 247163 248657 = primes90_6 := by
  unfold primes90_6
  exact primesIn_join_checked (a := 247163) (b := 247363) (c := 248657)
    (xs := segment90_6) (ys := primes90_7) (by decide) (by decide)
    segment90_6_eq primes90_7_eq

private def primes90_5 : List ℕ := segment90_5 ++ primes90_6

private theorem primes90_5_eq : primesIn 246963 248657 = primes90_5 := by
  unfold primes90_5
  exact primesIn_join_checked (a := 246963) (b := 247163) (c := 248657)
    (xs := segment90_5) (ys := primes90_6) (by decide) (by decide)
    segment90_5_eq primes90_6_eq

private def primes90_4 : List ℕ := segment90_4 ++ primes90_5

private theorem primes90_4_eq : primesIn 246763 248657 = primes90_4 := by
  unfold primes90_4
  exact primesIn_join_checked (a := 246763) (b := 246963) (c := 248657)
    (xs := segment90_4) (ys := primes90_5) (by decide) (by decide)
    segment90_4_eq primes90_5_eq

private def primes90_3 : List ℕ := segment90_3 ++ primes90_4

private theorem primes90_3_eq : primesIn 246563 248657 = primes90_3 := by
  unfold primes90_3
  exact primesIn_join_checked (a := 246563) (b := 246763) (c := 248657)
    (xs := segment90_3) (ys := primes90_4) (by decide) (by decide)
    segment90_3_eq primes90_4_eq

private def primes90_2 : List ℕ := segment90_2 ++ primes90_3

private theorem primes90_2_eq : primesIn 246363 248657 = primes90_2 := by
  unfold primes90_2
  exact primesIn_join_checked (a := 246363) (b := 246563) (c := 248657)
    (xs := segment90_2) (ys := primes90_3) (by decide) (by decide)
    segment90_2_eq primes90_3_eq

private def primes90_1 : List ℕ := segment90_1 ++ primes90_2

private theorem primes90_1_eq : primesIn 246163 248657 = primes90_1 := by
  unfold primes90_1
  exact primesIn_join_checked (a := 246163) (b := 246363) (c := 248657)
    (xs := segment90_1) (ys := primes90_2) (by decide) (by decide)
    segment90_1_eq primes90_2_eq

private def primes90_0 : List ℕ := segment90_0 ++ primes90_1

private theorem primes90_0_eq : primesIn 245963 248657 = primes90_0 := by
  unfold primes90_0
  exact primesIn_join_checked (a := 245963) (b := 246163) (c := 248657)
    (xs := segment90_0) (ys := primes90_1) (by decide) (by decide)
    segment90_0_eq primes90_1_eq

private def lengths90 : List ℕ := [1, 4, 2, 1, 1, 1, 4, 1, 2, 6, 3, 2, 1, 3, 2, 2, 1, 1, 1, 2, 1, 2, 2, 1, 1, 2, 4, 3, 1, 2, 3, 2, 9, 2, 11, 2, 2, 1, 3, 1, 1, 1, 3, 2, 3, 1, 2, 3, 2, 3, 1, 1, 2, 1, 1, 1, 3, 2, 1, 6, 1, 2, 3, 2, 2, 4, 1, 2, 1, 2, 3, 1, 1, 2, 1, 4, 1, 7, 2, 2, 2, 5, 2, 1, 1, 2, 6, 2, 1, 1, 2, 3, 1, 3, 1, 3, 5, 1, 2, 2]

theorem clusterBlock90 :
    VerifiedClusterBlock ⟨8800, 245963, some 245941⟩ ⟨8900, 248657, some 248641⟩ := by
  refine ⟨primes90_0, lengths90, primes90_0_eq, ?_, by decide +kernel⟩
  exact (encodedLengths_eq 8800 100 (by decide) (by decide +kernel)).trans (by decide +kernel)

private def segment91_0 : List ℕ := [248657, 248683, 248701, 248707, 248719, 248723, 248737, 248749, 248753, 248779, 248783, 248789, 248797, 248813, 248821, 248827, 248839, 248851]

private theorem segment91_0_eq : primesIn 248657 248857 = segment91_0 := by decide +kernel

private def segment91_1 : List ℕ := [248861, 248867, 248869, 248879, 248887, 248891, 248893, 248903, 248909, 248971, 248981, 248987, 249017, 249037]

private theorem segment91_1_eq : primesIn 248857 249057 = segment91_1 := by decide +kernel

private def segment91_2 : List ℕ := [249059, 249079, 249089, 249097, 249103, 249107, 249127, 249131, 249133, 249143, 249181, 249187, 249199, 249211, 249217, 249229, 249233, 249253]

private theorem segment91_2_eq : primesIn 249057 249257 = segment91_2 := by decide +kernel

private def segment91_3 : List ℕ := [249257, 249287, 249311, 249317, 249329, 249341, 249367, 249377, 249383, 249397, 249419, 249421, 249427, 249433, 249437, 249439, 249449]

private theorem segment91_3_eq : primesIn 249257 249457 = segment91_3 := by decide +kernel

private def segment91_4 : List ℕ := [249463, 249497, 249499, 249503, 249517, 249521, 249533, 249539, 249541, 249563, 249583, 249589, 249593, 249607, 249647]

private theorem segment91_4_eq : primesIn 249457 249657 = segment91_4 := by decide +kernel

private def segment91_5 : List ℕ := [249659, 249671, 249677, 249703, 249721, 249727, 249737, 249749, 249763, 249779, 249797, 249811, 249827, 249833, 249853]

private theorem segment91_5_eq : primesIn 249657 249857 = segment91_5 := by decide +kernel

private def segment91_6 : List ℕ := [249857, 249859, 249863, 249871, 249881, 249911, 249923, 249943, 249947, 249967, 249971, 249973, 249989, 250007, 250013, 250027, 250031, 250037, 250043, 250049, 250051]

private theorem segment91_6_eq : primesIn 249857 250057 = segment91_6 := by decide +kernel

private def segment91_7 : List ℕ := [250057, 250073, 250091, 250109, 250123, 250147, 250153, 250169, 250199, 250253]

private theorem segment91_7_eq : primesIn 250057 250257 = segment91_7 := by decide +kernel

private def segment91_8 : List ℕ := [250259, 250267, 250279, 250301, 250307, 250343, 250361, 250403, 250409, 250423, 250433, 250441, 250451]

private theorem segment91_8_eq : primesIn 250257 250457 = segment91_8 := by decide +kernel

private def segment91_9 : List ℕ := [250489, 250499, 250501, 250543, 250583, 250619, 250643]

private theorem segment91_9_eq : primesIn 250457 250657 = segment91_9 := by decide +kernel

private def segment91_10 : List ℕ := [250673, 250681, 250687, 250693, 250703, 250709, 250721, 250727, 250739, 250741, 250751, 250753, 250777, 250787, 250793, 250799, 250807, 250813, 250829, 250837, 250841, 250853]

private theorem segment91_10_eq : primesIn 250657 250857 = segment91_10 := by decide +kernel

private def segment91_11 : List ℕ := [250867, 250871, 250889, 250919, 250949, 250951, 250963, 250967, 250969, 250979, 250993, 251003, 251033, 251051]

private theorem segment91_11_eq : primesIn 250857 251057 = segment91_11 := by decide +kernel

private def segment91_12 : List ℕ := [251057, 251059, 251063, 251071, 251081, 251087, 251099, 251117, 251143, 251149, 251159, 251171, 251177, 251179, 251191, 251197, 251201, 251203, 251219, 251221, 251231, 251233]

private theorem segment91_12_eq : primesIn 251057 251257 = segment91_12 := by decide +kernel

private def segment91_13 : List ℕ := [251257, 251261, 251263, 251287, 251291, 251297, 251323, 251347, 251353, 251359, 251387, 251393, 251417, 251429, 251431, 251437, 251443]

private theorem segment91_13_eq : primesIn 251257 251457 = segment91_13 := by decide +kernel

private def segment91_14 : List ℕ := []

private theorem segment91_14_eq : primesIn 251457 251467 = segment91_14 := by decide +kernel

private def primes91_14 : List ℕ := segment91_14

private theorem primes91_14_eq : primesIn 251457 251467 = primes91_14 :=
  segment91_14_eq

private def primes91_13 : List ℕ := segment91_13 ++ primes91_14

private theorem primes91_13_eq : primesIn 251257 251467 = primes91_13 := by
  unfold primes91_13
  exact primesIn_join_checked (a := 251257) (b := 251457) (c := 251467)
    (xs := segment91_13) (ys := primes91_14) (by decide) (by decide)
    segment91_13_eq primes91_14_eq

private def primes91_12 : List ℕ := segment91_12 ++ primes91_13

private theorem primes91_12_eq : primesIn 251057 251467 = primes91_12 := by
  unfold primes91_12
  exact primesIn_join_checked (a := 251057) (b := 251257) (c := 251467)
    (xs := segment91_12) (ys := primes91_13) (by decide) (by decide)
    segment91_12_eq primes91_13_eq

private def primes91_11 : List ℕ := segment91_11 ++ primes91_12

private theorem primes91_11_eq : primesIn 250857 251467 = primes91_11 := by
  unfold primes91_11
  exact primesIn_join_checked (a := 250857) (b := 251057) (c := 251467)
    (xs := segment91_11) (ys := primes91_12) (by decide) (by decide)
    segment91_11_eq primes91_12_eq

private def primes91_10 : List ℕ := segment91_10 ++ primes91_11

private theorem primes91_10_eq : primesIn 250657 251467 = primes91_10 := by
  unfold primes91_10
  exact primesIn_join_checked (a := 250657) (b := 250857) (c := 251467)
    (xs := segment91_10) (ys := primes91_11) (by decide) (by decide)
    segment91_10_eq primes91_11_eq

private def primes91_9 : List ℕ := segment91_9 ++ primes91_10

private theorem primes91_9_eq : primesIn 250457 251467 = primes91_9 := by
  unfold primes91_9
  exact primesIn_join_checked (a := 250457) (b := 250657) (c := 251467)
    (xs := segment91_9) (ys := primes91_10) (by decide) (by decide)
    segment91_9_eq primes91_10_eq

private def primes91_8 : List ℕ := segment91_8 ++ primes91_9

private theorem primes91_8_eq : primesIn 250257 251467 = primes91_8 := by
  unfold primes91_8
  exact primesIn_join_checked (a := 250257) (b := 250457) (c := 251467)
    (xs := segment91_8) (ys := primes91_9) (by decide) (by decide)
    segment91_8_eq primes91_9_eq

private def primes91_7 : List ℕ := segment91_7 ++ primes91_8

private theorem primes91_7_eq : primesIn 250057 251467 = primes91_7 := by
  unfold primes91_7
  exact primesIn_join_checked (a := 250057) (b := 250257) (c := 251467)
    (xs := segment91_7) (ys := primes91_8) (by decide) (by decide)
    segment91_7_eq primes91_8_eq

private def primes91_6 : List ℕ := segment91_6 ++ primes91_7

private theorem primes91_6_eq : primesIn 249857 251467 = primes91_6 := by
  unfold primes91_6
  exact primesIn_join_checked (a := 249857) (b := 250057) (c := 251467)
    (xs := segment91_6) (ys := primes91_7) (by decide) (by decide)
    segment91_6_eq primes91_7_eq

private def primes91_5 : List ℕ := segment91_5 ++ primes91_6

private theorem primes91_5_eq : primesIn 249657 251467 = primes91_5 := by
  unfold primes91_5
  exact primesIn_join_checked (a := 249657) (b := 249857) (c := 251467)
    (xs := segment91_5) (ys := primes91_6) (by decide) (by decide)
    segment91_5_eq primes91_6_eq

private def primes91_4 : List ℕ := segment91_4 ++ primes91_5

private theorem primes91_4_eq : primesIn 249457 251467 = primes91_4 := by
  unfold primes91_4
  exact primesIn_join_checked (a := 249457) (b := 249657) (c := 251467)
    (xs := segment91_4) (ys := primes91_5) (by decide) (by decide)
    segment91_4_eq primes91_5_eq

private def primes91_3 : List ℕ := segment91_3 ++ primes91_4

private theorem primes91_3_eq : primesIn 249257 251467 = primes91_3 := by
  unfold primes91_3
  exact primesIn_join_checked (a := 249257) (b := 249457) (c := 251467)
    (xs := segment91_3) (ys := primes91_4) (by decide) (by decide)
    segment91_3_eq primes91_4_eq

private def primes91_2 : List ℕ := segment91_2 ++ primes91_3

private theorem primes91_2_eq : primesIn 249057 251467 = primes91_2 := by
  unfold primes91_2
  exact primesIn_join_checked (a := 249057) (b := 249257) (c := 251467)
    (xs := segment91_2) (ys := primes91_3) (by decide) (by decide)
    segment91_2_eq primes91_3_eq

private def primes91_1 : List ℕ := segment91_1 ++ primes91_2

private theorem primes91_1_eq : primesIn 248857 251467 = primes91_1 := by
  unfold primes91_1
  exact primesIn_join_checked (a := 248857) (b := 249057) (c := 251467)
    (xs := segment91_1) (ys := primes91_2) (by decide) (by decide)
    segment91_1_eq primes91_2_eq

private def primes91_0 : List ℕ := segment91_0 ++ primes91_1

private theorem primes91_0_eq : primesIn 248657 251467 = primes91_0 := by
  unfold primes91_0
  exact primesIn_join_checked (a := 248657) (b := 248857) (c := 251467)
    (xs := segment91_0) (ys := primes91_1) (by decide) (by decide)
    segment91_0_eq primes91_1_eq

private def lengths91 : List ℕ := [1, 1, 2, 2, 1, 2, 4, 3, 1, 10, 3, 1, 1, 1, 5, 4, 2, 1, 2, 2, 2, 1, 2, 1, 1, 3, 1, 7, 1, 3, 2, 3, 1, 3, 1, 1, 1, 2, 1, 3, 1, 1, 1, 1, 1, 2, 6, 1, 1, 2, 3, 1, 2, 7, 1, 1, 1, 1, 2, 1, 1, 3, 1, 2, 1, 1, 2, 4, 3, 1, 1, 1, 1, 6, 2, 4, 6, 3, 1, 2, 1, 1, 2, 4, 2, 1, 7, 1, 1, 3, 3, 4, 4, 3, 3, 1, 3, 2, 1, 4]

theorem clusterBlock91 :
    VerifiedClusterBlock ⟨8900, 248657, some 248641⟩ ⟨9000, 251467, some 251443⟩ := by
  refine ⟨primes91_0, lengths91, primes91_0_eq, ?_, by decide +kernel⟩
  exact (encodedLengths_eq 8900 100 (by decide) (by decide +kernel)).trans (by decide +kernel)

private def segment92_0 : List ℕ := [251467, 251473, 251477, 251483, 251491, 251501, 251513, 251519, 251527, 251533, 251539, 251543, 251561, 251567, 251609, 251611, 251621, 251623, 251639, 251653, 251663]

private theorem segment92_0_eq : primesIn 251467 251667 = segment92_0 := by decide +kernel

private def segment92_1 : List ℕ := [251677, 251701, 251707, 251737, 251761, 251789, 251791, 251809, 251831, 251833, 251843, 251857, 251861]

private theorem segment92_1_eq : primesIn 251667 251867 = segment92_1 := by decide +kernel

private def segment92_2 : List ℕ := [251879, 251887, 251893, 251897, 251903, 251917, 251939, 251941, 251947, 251969, 251971, 251983, 252001, 252013, 252017, 252029, 252037]

private theorem segment92_2_eq : primesIn 251867 252067 = segment92_2 := by decide +kernel

private def segment92_3 : List ℕ := [252079, 252101, 252139, 252143, 252151, 252157, 252163, 252169, 252173, 252181, 252193, 252209, 252223, 252233, 252253]

private theorem segment92_3_eq : primesIn 252067 252267 = segment92_3 := by decide +kernel

private def segment92_4 : List ℕ := [252277, 252283, 252289, 252293, 252313, 252319, 252323, 252341, 252359, 252383, 252391, 252401, 252409, 252419, 252431, 252443, 252449, 252457, 252463]

private theorem segment92_4_eq : primesIn 252267 252467 = segment92_4 := by decide +kernel

private def segment92_5 : List ℕ := [252481, 252509, 252533, 252541, 252559, 252583, 252589, 252607, 252611, 252617, 252641]

private theorem segment92_5_eq : primesIn 252467 252667 = segment92_5 := by decide +kernel

private def segment92_6 : List ℕ := [252667, 252691, 252709, 252713, 252727, 252731, 252737, 252761, 252767, 252779, 252817, 252823, 252827, 252829]

private theorem segment92_6_eq : primesIn 252667 252867 = segment92_6 := by decide +kernel

private def segment92_7 : List ℕ := [252869, 252877, 252881, 252887, 252893, 252899, 252911, 252913, 252919, 252937, 252949, 252971, 252979, 252983, 253003, 253013, 253049, 253063]

private theorem segment92_7_eq : primesIn 252867 253067 = segment92_7 := by decide +kernel

private def segment92_8 : List ℕ := [253081, 253103, 253109, 253133, 253153, 253157, 253159, 253229, 253243, 253247]

private theorem segment92_8_eq : primesIn 253067 253267 = segment92_8 := by decide +kernel

private def segment92_9 : List ℕ := [253273, 253307, 253321, 253343, 253349, 253361, 253367, 253369, 253381, 253387, 253417, 253423, 253427, 253433, 253439, 253447]

private theorem segment92_9_eq : primesIn 253267 253467 = segment92_9 := by decide +kernel

private def segment92_10 : List ℕ := [253469, 253481, 253493, 253501, 253507, 253531, 253537, 253543, 253553, 253567, 253573, 253601, 253607, 253609, 253613, 253633, 253637, 253639, 253651, 253661]

private theorem segment92_10_eq : primesIn 253467 253667 = segment92_10 := by decide +kernel

private def segment92_11 : List ℕ := [253679, 253681, 253703, 253717, 253733, 253741, 253751, 253763, 253769, 253777, 253787, 253789, 253801, 253811, 253819, 253823, 253853]

private theorem segment92_11_eq : primesIn 253667 253867 = segment92_11 := by decide +kernel

private def segment92_12 : List ℕ := [253867, 253871, 253879, 253901, 253907, 253909, 253919, 253937, 253949, 253951, 253969, 253987, 253993, 253999, 254003, 254021, 254027, 254039, 254041, 254047, 254053]

private theorem segment92_12_eq : primesIn 253867 254067 = segment92_12 := by decide +kernel

private def segment92_13 : List ℕ := [254071, 254083, 254119, 254141, 254147, 254161, 254179]

private theorem segment92_13_eq : primesIn 254067 254197 = segment92_13 := by decide +kernel

private def primes92_13 : List ℕ := segment92_13

private theorem primes92_13_eq : primesIn 254067 254197 = primes92_13 :=
  segment92_13_eq

private def primes92_12 : List ℕ := segment92_12 ++ primes92_13

private theorem primes92_12_eq : primesIn 253867 254197 = primes92_12 := by
  unfold primes92_12
  exact primesIn_join_checked (a := 253867) (b := 254067) (c := 254197)
    (xs := segment92_12) (ys := primes92_13) (by decide) (by decide)
    segment92_12_eq primes92_13_eq

private def primes92_11 : List ℕ := segment92_11 ++ primes92_12

private theorem primes92_11_eq : primesIn 253667 254197 = primes92_11 := by
  unfold primes92_11
  exact primesIn_join_checked (a := 253667) (b := 253867) (c := 254197)
    (xs := segment92_11) (ys := primes92_12) (by decide) (by decide)
    segment92_11_eq primes92_12_eq

private def primes92_10 : List ℕ := segment92_10 ++ primes92_11

private theorem primes92_10_eq : primesIn 253467 254197 = primes92_10 := by
  unfold primes92_10
  exact primesIn_join_checked (a := 253467) (b := 253667) (c := 254197)
    (xs := segment92_10) (ys := primes92_11) (by decide) (by decide)
    segment92_10_eq primes92_11_eq

private def primes92_9 : List ℕ := segment92_9 ++ primes92_10

private theorem primes92_9_eq : primesIn 253267 254197 = primes92_9 := by
  unfold primes92_9
  exact primesIn_join_checked (a := 253267) (b := 253467) (c := 254197)
    (xs := segment92_9) (ys := primes92_10) (by decide) (by decide)
    segment92_9_eq primes92_10_eq

private def primes92_8 : List ℕ := segment92_8 ++ primes92_9

private theorem primes92_8_eq : primesIn 253067 254197 = primes92_8 := by
  unfold primes92_8
  exact primesIn_join_checked (a := 253067) (b := 253267) (c := 254197)
    (xs := segment92_8) (ys := primes92_9) (by decide) (by decide)
    segment92_8_eq primes92_9_eq

private def primes92_7 : List ℕ := segment92_7 ++ primes92_8

private theorem primes92_7_eq : primesIn 252867 254197 = primes92_7 := by
  unfold primes92_7
  exact primesIn_join_checked (a := 252867) (b := 253067) (c := 254197)
    (xs := segment92_7) (ys := primes92_8) (by decide) (by decide)
    segment92_7_eq primes92_8_eq

private def primes92_6 : List ℕ := segment92_6 ++ primes92_7

private theorem primes92_6_eq : primesIn 252667 254197 = primes92_6 := by
  unfold primes92_6
  exact primesIn_join_checked (a := 252667) (b := 252867) (c := 254197)
    (xs := segment92_6) (ys := primes92_7) (by decide) (by decide)
    segment92_6_eq primes92_7_eq

private def primes92_5 : List ℕ := segment92_5 ++ primes92_6

private theorem primes92_5_eq : primesIn 252467 254197 = primes92_5 := by
  unfold primes92_5
  exact primesIn_join_checked (a := 252467) (b := 252667) (c := 254197)
    (xs := segment92_5) (ys := primes92_6) (by decide) (by decide)
    segment92_5_eq primes92_6_eq

private def primes92_4 : List ℕ := segment92_4 ++ primes92_5

private theorem primes92_4_eq : primesIn 252267 254197 = primes92_4 := by
  unfold primes92_4
  exact primesIn_join_checked (a := 252267) (b := 252467) (c := 254197)
    (xs := segment92_4) (ys := primes92_5) (by decide) (by decide)
    segment92_4_eq primes92_5_eq

private def primes92_3 : List ℕ := segment92_3 ++ primes92_4

private theorem primes92_3_eq : primesIn 252067 254197 = primes92_3 := by
  unfold primes92_3
  exact primesIn_join_checked (a := 252067) (b := 252267) (c := 254197)
    (xs := segment92_3) (ys := primes92_4) (by decide) (by decide)
    segment92_3_eq primes92_4_eq

private def primes92_2 : List ℕ := segment92_2 ++ primes92_3

private theorem primes92_2_eq : primesIn 251867 254197 = primes92_2 := by
  unfold primes92_2
  exact primesIn_join_checked (a := 251867) (b := 252067) (c := 254197)
    (xs := segment92_2) (ys := primes92_3) (by decide) (by decide)
    segment92_2_eq primes92_3_eq

private def primes92_1 : List ℕ := segment92_1 ++ primes92_2

private theorem primes92_1_eq : primesIn 251667 254197 = primes92_1 := by
  unfold primes92_1
  exact primesIn_join_checked (a := 251667) (b := 251867) (c := 254197)
    (xs := segment92_1) (ys := primes92_2) (by decide) (by decide)
    segment92_1_eq primes92_2_eq

private def primes92_0 : List ℕ := segment92_0 ++ primes92_1

private theorem primes92_0_eq : primesIn 251467 254197 = primes92_0 := by
  unfold primes92_0
  exact primesIn_join_checked (a := 251467) (b := 251667) (c := 254197)
    (xs := segment92_0) (ys := primes92_1) (by decide) (by decide)
    segment92_0_eq primes92_1_eq

private def lengths92 : List ℕ := [6, 6, 2, 4, 1, 2, 1, 2, 1, 1, 2, 1, 3, 2, 5, 1, 3, 2, 1, 1, 2, 2, 1, 1, 8, 1, 1, 2, 1, 4, 3, 1, 1, 5, 1, 4, 1, 1, 2, 1, 2, 3, 1, 1, 1, 2, 3, 2, 1, 4, 6, 3, 1, 1, 3, 2, 1, 1, 1, 2, 1, 3, 1, 2, 1, 1, 1, 2, 3, 2, 6, 1, 1, 3, 4, 2, 4, 3, 2, 2, 1, 1, 3, 5, 4, 1, 3, 4, 1, 2, 1, 4, 2, 4, 1, 1, 1, 2, 1, 1]

theorem clusterBlock92 :
    VerifiedClusterBlock ⟨9000, 251467, some 251443⟩ ⟨9100, 254197, some 254179⟩ := by
  refine ⟨primes92_0, lengths92, primes92_0_eq, ?_, by decide +kernel⟩
  exact (encodedLengths_eq 9000 100 (by decide) (by decide +kernel)).trans (by decide +kernel)

private def segment93_0 : List ℕ := [254197, 254207, 254209, 254213, 254249, 254257, 254279, 254281, 254291, 254299, 254329, 254369, 254377, 254383, 254389]

private theorem segment93_0_eq : primesIn 254197 254397 = segment93_0 := by decide +kernel

private def segment93_1 : List ℕ := [254407, 254413, 254437, 254447, 254461, 254489, 254491, 254519, 254537, 254557, 254593]

private theorem segment93_1_eq : primesIn 254397 254597 = segment93_1 := by decide +kernel

private def segment93_2 : List ℕ := [254623, 254627, 254647, 254659, 254663, 254699, 254713, 254729, 254731, 254741, 254747, 254753, 254773, 254777, 254783, 254791]

private theorem segment93_2_eq : primesIn 254597 254797 = segment93_2 := by decide +kernel

private def segment93_3 : List ℕ := [254803, 254827, 254831, 254833, 254857, 254869, 254873, 254879, 254887, 254899, 254911, 254927, 254929, 254941, 254959, 254963, 254971, 254977, 254987, 254993]

private theorem segment93_3_eq : primesIn 254797 254997 = segment93_3 := by decide +kernel

private def segment93_4 : List ℕ := [255007, 255019, 255023, 255043, 255049, 255053, 255071, 255077, 255083, 255097, 255107, 255121, 255127, 255133, 255137, 255149, 255173, 255179, 255181, 255191, 255193]

private theorem segment93_4_eq : primesIn 254997 255197 = segment93_4 := by decide +kernel

private def segment93_5 : List ℕ := [255197, 255209, 255217, 255239, 255247, 255251, 255253, 255259, 255313, 255329, 255349, 255361, 255371, 255383]

private theorem segment93_5_eq : primesIn 255197 255397 = segment93_5 := by decide +kernel

private def segment93_6 : List ℕ := [255413, 255419, 255443, 255457, 255467, 255469, 255473, 255487, 255499, 255503, 255511, 255517, 255523, 255551, 255571, 255587, 255589]

private theorem segment93_6_eq : primesIn 255397 255597 = segment93_6 := by decide +kernel

private def segment93_7 : List ℕ := [255613, 255617, 255637, 255641, 255649, 255653, 255659, 255667, 255679, 255709, 255713, 255733, 255743, 255757, 255763, 255767]

private theorem segment93_7_eq : primesIn 255597 255797 = segment93_7 := by decide +kernel

private def segment93_8 : List ℕ := [255803, 255839, 255841, 255847, 255851, 255859, 255869, 255877, 255887, 255907, 255917, 255919, 255923, 255947, 255961, 255971, 255973, 255977, 255989]

private theorem segment93_8_eq : primesIn 255797 255997 = segment93_8 := by decide +kernel

private def segment93_9 : List ℕ := [256019, 256021, 256031, 256033, 256049, 256057, 256079, 256093, 256117, 256121, 256129, 256133, 256147, 256163, 256169, 256181, 256187, 256189]

private theorem segment93_9_eq : primesIn 255997 256197 = segment93_9 := by decide +kernel

private def segment93_10 : List ℕ := [256199, 256211, 256219, 256279, 256301, 256307, 256313, 256337, 256349, 256363, 256369, 256391, 256393]

private theorem segment93_10_eq : primesIn 256197 256397 = segment93_10 := by decide +kernel

private def segment93_11 : List ℕ := [256423, 256441, 256469, 256471, 256483, 256489, 256493, 256499, 256517, 256541, 256561, 256567, 256577, 256579, 256589]

private theorem segment93_11_eq : primesIn 256397 256597 = segment93_11 := by decide +kernel

private def segment93_12 : List ℕ := [256603, 256609, 256639, 256643, 256651, 256661, 256687, 256699, 256721, 256723, 256757, 256771]

private theorem segment93_12_eq : primesIn 256597 256797 = segment93_12 := by decide +kernel

private def segment93_13 : List ℕ := [256799, 256801, 256813, 256831, 256873, 256877, 256889, 256901, 256903, 256931, 256939]

private theorem segment93_13_eq : primesIn 256797 256957 = segment93_13 := by decide +kernel

private def primes93_13 : List ℕ := segment93_13

private theorem primes93_13_eq : primesIn 256797 256957 = primes93_13 :=
  segment93_13_eq

private def primes93_12 : List ℕ := segment93_12 ++ primes93_13

private theorem primes93_12_eq : primesIn 256597 256957 = primes93_12 := by
  unfold primes93_12
  exact primesIn_join_checked (a := 256597) (b := 256797) (c := 256957)
    (xs := segment93_12) (ys := primes93_13) (by decide) (by decide)
    segment93_12_eq primes93_13_eq

private def primes93_11 : List ℕ := segment93_11 ++ primes93_12

private theorem primes93_11_eq : primesIn 256397 256957 = primes93_11 := by
  unfold primes93_11
  exact primesIn_join_checked (a := 256397) (b := 256597) (c := 256957)
    (xs := segment93_11) (ys := primes93_12) (by decide) (by decide)
    segment93_11_eq primes93_12_eq

private def primes93_10 : List ℕ := segment93_10 ++ primes93_11

private theorem primes93_10_eq : primesIn 256197 256957 = primes93_10 := by
  unfold primes93_10
  exact primesIn_join_checked (a := 256197) (b := 256397) (c := 256957)
    (xs := segment93_10) (ys := primes93_11) (by decide) (by decide)
    segment93_10_eq primes93_11_eq

private def primes93_9 : List ℕ := segment93_9 ++ primes93_10

private theorem primes93_9_eq : primesIn 255997 256957 = primes93_9 := by
  unfold primes93_9
  exact primesIn_join_checked (a := 255997) (b := 256197) (c := 256957)
    (xs := segment93_9) (ys := primes93_10) (by decide) (by decide)
    segment93_9_eq primes93_10_eq

private def primes93_8 : List ℕ := segment93_8 ++ primes93_9

private theorem primes93_8_eq : primesIn 255797 256957 = primes93_8 := by
  unfold primes93_8
  exact primesIn_join_checked (a := 255797) (b := 255997) (c := 256957)
    (xs := segment93_8) (ys := primes93_9) (by decide) (by decide)
    segment93_8_eq primes93_9_eq

private def primes93_7 : List ℕ := segment93_7 ++ primes93_8

private theorem primes93_7_eq : primesIn 255597 256957 = primes93_7 := by
  unfold primes93_7
  exact primesIn_join_checked (a := 255597) (b := 255797) (c := 256957)
    (xs := segment93_7) (ys := primes93_8) (by decide) (by decide)
    segment93_7_eq primes93_8_eq

private def primes93_6 : List ℕ := segment93_6 ++ primes93_7

private theorem primes93_6_eq : primesIn 255397 256957 = primes93_6 := by
  unfold primes93_6
  exact primesIn_join_checked (a := 255397) (b := 255597) (c := 256957)
    (xs := segment93_6) (ys := primes93_7) (by decide) (by decide)
    segment93_6_eq primes93_7_eq

private def primes93_5 : List ℕ := segment93_5 ++ primes93_6

private theorem primes93_5_eq : primesIn 255197 256957 = primes93_5 := by
  unfold primes93_5
  exact primesIn_join_checked (a := 255197) (b := 255397) (c := 256957)
    (xs := segment93_5) (ys := primes93_6) (by decide) (by decide)
    segment93_5_eq primes93_6_eq

private def primes93_4 : List ℕ := segment93_4 ++ primes93_5

private theorem primes93_4_eq : primesIn 254997 256957 = primes93_4 := by
  unfold primes93_4
  exact primesIn_join_checked (a := 254997) (b := 255197) (c := 256957)
    (xs := segment93_4) (ys := primes93_5) (by decide) (by decide)
    segment93_4_eq primes93_5_eq

private def primes93_3 : List ℕ := segment93_3 ++ primes93_4

private theorem primes93_3_eq : primesIn 254797 256957 = primes93_3 := by
  unfold primes93_3
  exact primesIn_join_checked (a := 254797) (b := 254997) (c := 256957)
    (xs := segment93_3) (ys := primes93_4) (by decide) (by decide)
    segment93_3_eq primes93_4_eq

private def primes93_2 : List ℕ := segment93_2 ++ primes93_3

private theorem primes93_2_eq : primesIn 254597 256957 = primes93_2 := by
  unfold primes93_2
  exact primesIn_join_checked (a := 254597) (b := 254797) (c := 256957)
    (xs := segment93_2) (ys := primes93_3) (by decide) (by decide)
    segment93_2_eq primes93_3_eq

private def primes93_1 : List ℕ := segment93_1 ++ primes93_2

private theorem primes93_1_eq : primesIn 254397 256957 = primes93_1 := by
  unfold primes93_1
  exact primesIn_join_checked (a := 254397) (b := 254597) (c := 256957)
    (xs := segment93_1) (ys := primes93_2) (by decide) (by decide)
    segment93_1_eq primes93_2_eq

private def primes93_0 : List ℕ := segment93_0 ++ primes93_1

private theorem primes93_0_eq : primesIn 254197 256957 = primes93_0 := by
  unfold primes93_0
  exact primesIn_join_checked (a := 254197) (b := 254397) (c := 256957)
    (xs := segment93_0) (ys := primes93_1) (by decide) (by decide)
    segment93_0_eq primes93_1_eq

private def lengths93 : List ℕ := [4, 2, 4, 1, 4, 2, 2, 1, 2, 1, 1, 1, 1, 2, 1, 2, 1, 1, 5, 4, 1, 3, 1, 4, 1, 1, 2, 1, 6, 1, 2, 3, 3, 2, 4, 1, 6, 2, 5, 1, 1, 1, 2, 1, 2, 1, 4, 1, 5, 1, 1, 2, 2, 6, 1, 2, 2, 3, 1, 8, 4, 1, 4, 1, 4, 2, 1, 1, 4, 1, 2, 4, 2, 1, 3, 1, 1, 2, 2, 1, 1, 2, 4, 1, 1, 5, 2, 4, 1, 1, 2, 1, 1, 2, 1, 1, 2, 1, 2, 2]

theorem clusterBlock93 :
    VerifiedClusterBlock ⟨9100, 254197, some 254179⟩ ⟨9200, 256957, some 256939⟩ := by
  refine ⟨primes93_0, lengths93, primes93_0_eq, ?_, by decide +kernel⟩
  exact (encodedLengths_eq 9100 100 (by decide) (by decide +kernel)).trans (by decide +kernel)

private def segment94_0 : List ℕ := [256957, 256967, 256981, 257003, 257017, 257053, 257069, 257077, 257093, 257099, 257107, 257123, 257141]

private theorem segment94_0_eq : primesIn 256957 257157 = segment94_0 := by decide +kernel

private def segment94_1 : List ℕ := [257161, 257171, 257177, 257189, 257219, 257221, 257239, 257249, 257263, 257273, 257281, 257287, 257293, 257297, 257311, 257321, 257339, 257351, 257353]

private theorem segment94_1_eq : primesIn 257157 257357 = segment94_1 := by decide +kernel

private def segment94_2 : List ℕ := [257371, 257381, 257399, 257401, 257407, 257437, 257443, 257447, 257459, 257473, 257489, 257497, 257501, 257503, 257519, 257539]

private theorem segment94_2_eq : primesIn 257357 257557 = segment94_2 := by decide +kernel

private def segment94_3 : List ℕ := [257561, 257591, 257611, 257627, 257639, 257657, 257671, 257687, 257689, 257707, 257711, 257713, 257717, 257731]

private theorem segment94_3_eq : primesIn 257557 257757 = segment94_3 := by decide +kernel

private def segment94_4 : List ℕ := [257783, 257791, 257797, 257837, 257857, 257861, 257863, 257867, 257869, 257879, 257893, 257903, 257921, 257947, 257953]

private theorem segment94_4_eq : primesIn 257757 257957 = segment94_4 := by decide +kernel

private def segment94_5 : List ℕ := [257981, 257987, 257989, 257993, 258019, 258023, 258031, 258061, 258067, 258101, 258107, 258109, 258113, 258119, 258127, 258131, 258143]

private theorem segment94_5_eq : primesIn 257957 258157 = segment94_5 := by decide +kernel

private def segment94_6 : List ℕ := [258157, 258161, 258173, 258197, 258211, 258233, 258241, 258253, 258277, 258283, 258299, 258317, 258319, 258329, 258331, 258337, 258353]

private theorem segment94_6_eq : primesIn 258157 258357 = segment94_6 := by decide +kernel

private def segment94_7 : List ℕ := [258373, 258389, 258403, 258407, 258413, 258421, 258437, 258443, 258449, 258469, 258487, 258491, 258499, 258521, 258527, 258539, 258551]

private theorem segment94_7_eq : primesIn 258357 258557 = segment94_7 := by decide +kernel

private def segment94_8 : List ℕ := [258563, 258569, 258581, 258607, 258611, 258613, 258617, 258623, 258631, 258637, 258659, 258673, 258677, 258691, 258697, 258703, 258707, 258721, 258733, 258737, 258743]

private theorem segment94_8_eq : primesIn 258557 258757 = segment94_8 := by decide +kernel

private def segment94_9 : List ℕ := [258763, 258779, 258787, 258803, 258809, 258827, 258847, 258871, 258887, 258917, 258919, 258949]

private theorem segment94_9_eq : primesIn 258757 258957 = segment94_9 := by decide +kernel

private def segment94_10 : List ℕ := [258959, 258967, 258971, 258977, 258983, 258991, 259001, 259009, 259019, 259033, 259099, 259121, 259123, 259151]

private theorem segment94_10_eq : primesIn 258957 259157 = segment94_10 := by decide +kernel

private def segment94_11 : List ℕ := [259157, 259159, 259163, 259169, 259177, 259183, 259201, 259211, 259213, 259219, 259229, 259271, 259277, 259309, 259321, 259339]

private theorem segment94_11_eq : primesIn 259157 259357 = segment94_11 := by decide +kernel

private def segment94_12 : List ℕ := [259379, 259381, 259387, 259397, 259411, 259421, 259429, 259451, 259453, 259459, 259499, 259507, 259517, 259531, 259537, 259547]

private theorem segment94_12_eq : primesIn 259357 259557 = segment94_12 := by decide +kernel

private def segment94_13 : List ℕ := [259577, 259583, 259603, 259619, 259621, 259627, 259631, 259639, 259643, 259657, 259667]

private theorem segment94_13_eq : primesIn 259557 259681 = segment94_13 := by decide +kernel

private def primes94_13 : List ℕ := segment94_13

private theorem primes94_13_eq : primesIn 259557 259681 = primes94_13 :=
  segment94_13_eq

private def primes94_12 : List ℕ := segment94_12 ++ primes94_13

private theorem primes94_12_eq : primesIn 259357 259681 = primes94_12 := by
  unfold primes94_12
  exact primesIn_join_checked (a := 259357) (b := 259557) (c := 259681)
    (xs := segment94_12) (ys := primes94_13) (by decide) (by decide)
    segment94_12_eq primes94_13_eq

private def primes94_11 : List ℕ := segment94_11 ++ primes94_12

private theorem primes94_11_eq : primesIn 259157 259681 = primes94_11 := by
  unfold primes94_11
  exact primesIn_join_checked (a := 259157) (b := 259357) (c := 259681)
    (xs := segment94_11) (ys := primes94_12) (by decide) (by decide)
    segment94_11_eq primes94_12_eq

private def primes94_10 : List ℕ := segment94_10 ++ primes94_11

private theorem primes94_10_eq : primesIn 258957 259681 = primes94_10 := by
  unfold primes94_10
  exact primesIn_join_checked (a := 258957) (b := 259157) (c := 259681)
    (xs := segment94_10) (ys := primes94_11) (by decide) (by decide)
    segment94_10_eq primes94_11_eq

private def primes94_9 : List ℕ := segment94_9 ++ primes94_10

private theorem primes94_9_eq : primesIn 258757 259681 = primes94_9 := by
  unfold primes94_9
  exact primesIn_join_checked (a := 258757) (b := 258957) (c := 259681)
    (xs := segment94_9) (ys := primes94_10) (by decide) (by decide)
    segment94_9_eq primes94_10_eq

private def primes94_8 : List ℕ := segment94_8 ++ primes94_9

private theorem primes94_8_eq : primesIn 258557 259681 = primes94_8 := by
  unfold primes94_8
  exact primesIn_join_checked (a := 258557) (b := 258757) (c := 259681)
    (xs := segment94_8) (ys := primes94_9) (by decide) (by decide)
    segment94_8_eq primes94_9_eq

private def primes94_7 : List ℕ := segment94_7 ++ primes94_8

private theorem primes94_7_eq : primesIn 258357 259681 = primes94_7 := by
  unfold primes94_7
  exact primesIn_join_checked (a := 258357) (b := 258557) (c := 259681)
    (xs := segment94_7) (ys := primes94_8) (by decide) (by decide)
    segment94_7_eq primes94_8_eq

private def primes94_6 : List ℕ := segment94_6 ++ primes94_7

private theorem primes94_6_eq : primesIn 258157 259681 = primes94_6 := by
  unfold primes94_6
  exact primesIn_join_checked (a := 258157) (b := 258357) (c := 259681)
    (xs := segment94_6) (ys := primes94_7) (by decide) (by decide)
    segment94_6_eq primes94_7_eq

private def primes94_5 : List ℕ := segment94_5 ++ primes94_6

private theorem primes94_5_eq : primesIn 257957 259681 = primes94_5 := by
  unfold primes94_5
  exact primesIn_join_checked (a := 257957) (b := 258157) (c := 259681)
    (xs := segment94_5) (ys := primes94_6) (by decide) (by decide)
    segment94_5_eq primes94_6_eq

private def primes94_4 : List ℕ := segment94_4 ++ primes94_5

private theorem primes94_4_eq : primesIn 257757 259681 = primes94_4 := by
  unfold primes94_4
  exact primesIn_join_checked (a := 257757) (b := 257957) (c := 259681)
    (xs := segment94_4) (ys := primes94_5) (by decide) (by decide)
    segment94_4_eq primes94_5_eq

private def primes94_3 : List ℕ := segment94_3 ++ primes94_4

private theorem primes94_3_eq : primesIn 257557 259681 = primes94_3 := by
  unfold primes94_3
  exact primesIn_join_checked (a := 257557) (b := 257757) (c := 259681)
    (xs := segment94_3) (ys := primes94_4) (by decide) (by decide)
    segment94_3_eq primes94_4_eq

private def primes94_2 : List ℕ := segment94_2 ++ primes94_3

private theorem primes94_2_eq : primesIn 257357 259681 = primes94_2 := by
  unfold primes94_2
  exact primesIn_join_checked (a := 257357) (b := 257557) (c := 259681)
    (xs := segment94_2) (ys := primes94_3) (by decide) (by decide)
    segment94_2_eq primes94_3_eq

private def primes94_1 : List ℕ := segment94_1 ++ primes94_2

private theorem primes94_1_eq : primesIn 257157 259681 = primes94_1 := by
  unfold primes94_1
  exact primesIn_join_checked (a := 257157) (b := 257357) (c := 259681)
    (xs := segment94_1) (ys := primes94_2) (by decide) (by decide)
    segment94_1_eq primes94_2_eq

private def primes94_0 : List ℕ := segment94_0 ++ primes94_1

private theorem primes94_0_eq : primesIn 256957 259681 = primes94_0 := by
  unfold primes94_0
  exact primesIn_join_checked (a := 256957) (b := 257157) (c := 259681)
    (xs := segment94_0) (ys := primes94_1) (by decide) (by decide)
    segment94_0_eq primes94_1_eq

private def lengths94 : List ℕ := [2, 1, 1, 1, 1, 2, 3, 1, 1, 3, 1, 2, 2, 6, 2, 1, 2, 2, 3, 3, 1, 1, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 4, 1, 3, 1, 6, 2, 1, 2, 4, 3, 2, 7, 1, 2, 1, 1, 1, 2, 1, 2, 1, 5, 1, 1, 1, 4, 3, 1, 3, 2, 1, 1, 2, 1, 7, 1, 2, 4, 1, 3, 1, 2, 2, 1, 1, 1, 1, 2, 10, 1, 1, 2, 7, 5, 2, 1, 1, 1, 4, 3, 3, 3, 3, 2, 1, 6, 2]

theorem clusterBlock94 :
    VerifiedClusterBlock ⟨9200, 256957, some 256939⟩ ⟨9300, 259681, some 259667⟩ := by
  refine ⟨primes94_0, lengths94, primes94_0_eq, ?_, by decide +kernel⟩
  exact (encodedLengths_eq 9200 100 (by decide) (by decide +kernel)).trans (by decide +kernel)
