import Blocks

private def segment15_0 : List ℕ := [37831, 37847, 37853, 37861, 37871, 37879, 37889, 37897, 37907, 37951, 37957, 37963, 37967, 37987, 37991, 37993, 37997, 38011]

private theorem segment15_0_eq : primesIn 37831 38031 = segment15_0 := by decide +kernel

private def segment15_1 : List ℕ := [38039, 38047, 38053, 38069, 38083, 38113, 38119, 38149, 38153, 38167, 38177, 38183, 38189, 38197, 38201, 38219]

private theorem segment15_1_eq : primesIn 38031 38231 = segment15_1 := by decide +kernel

private def segment15_2 : List ℕ := [38231, 38237, 38239, 38261, 38273, 38281, 38287, 38299, 38303, 38317, 38321, 38327, 38329, 38333, 38351, 38371, 38377, 38393]

private theorem segment15_2_eq : primesIn 38231 38431 = segment15_2 := by decide +kernel

private def segment15_3 : List ℕ := [38431, 38447, 38449, 38453, 38459, 38461, 38501, 38543, 38557, 38561, 38567, 38569, 38593, 38603, 38609, 38611, 38629]

private theorem segment15_3_eq : primesIn 38431 38631 = segment15_3 := by decide +kernel

private def segment15_4 : List ℕ := [38639, 38651, 38653, 38669, 38671, 38677, 38693, 38699, 38707, 38711, 38713, 38723, 38729, 38737, 38747, 38749, 38767, 38783, 38791, 38803, 38821]

private theorem segment15_4_eq : primesIn 38631 38831 = segment15_4 := by decide +kernel

private def segment15_5 : List ℕ := [38833, 38839, 38851, 38861, 38867, 38873, 38891, 38903, 38917, 38921, 38923, 38933, 38953, 38959, 38971, 38977, 38993, 39019, 39023]

private theorem segment15_5_eq : primesIn 38831 39031 = segment15_5 := by decide +kernel

private def segment15_6 : List ℕ := [39041, 39043, 39047, 39079, 39089, 39097, 39103, 39107, 39113, 39119, 39133, 39139, 39157, 39161, 39163, 39181, 39191, 39199, 39209, 39217, 39227, 39229]

private theorem segment15_6_eq : primesIn 39031 39231 = segment15_6 := by decide +kernel

private def segment15_7 : List ℕ := [39233, 39239, 39241, 39251, 39293, 39301, 39313, 39317, 39323, 39341, 39343, 39359, 39367, 39371, 39373, 39383, 39397, 39409, 39419]

private theorem segment15_7_eq : primesIn 39231 39431 = segment15_7 := by decide +kernel

private def segment15_8 : List ℕ := [39439, 39443, 39451, 39461, 39499, 39503, 39509, 39511, 39521, 39541, 39551, 39563, 39569, 39581, 39607, 39619, 39623]

private theorem segment15_8_eq : primesIn 39431 39631 = segment15_8 := by decide +kernel

private def segment15_9 : List ℕ := [39631, 39659, 39667, 39671, 39679, 39703, 39709, 39719, 39727, 39733, 39749, 39761, 39769, 39779, 39791, 39799, 39821, 39827, 39829]

private theorem segment15_9_eq : primesIn 39631 39831 = segment15_9 := by decide +kernel

private def segment15_10 : List ℕ := [39839, 39841, 39847, 39857, 39863, 39869, 39877, 39883, 39887, 39901, 39929, 39937, 39953, 39971, 39979, 39983, 39989, 40009, 40013]

private theorem segment15_10_eq : primesIn 39831 40031 = segment15_10 := by decide +kernel

private def segment15_11 : List ℕ := [40031, 40037, 40039, 40063, 40087, 40093, 40099, 40111, 40123, 40127, 40129, 40151, 40153, 40163, 40169, 40177, 40189, 40193, 40213]

private theorem segment15_11_eq : primesIn 40031 40231 = segment15_11 := by decide +kernel

private def segment15_12 : List ℕ := [40231, 40237, 40241, 40253, 40277, 40283, 40289, 40343, 40351, 40357, 40361, 40387, 40423, 40427, 40429]

private theorem segment15_12_eq : primesIn 40231 40431 = segment15_12 := by decide +kernel

private def segment15_13 : List ℕ := [40433, 40459, 40471, 40483, 40487, 40493, 40499, 40507, 40519, 40529, 40531, 40543, 40559, 40577, 40583, 40591, 40597, 40609, 40627]

private theorem segment15_13_eq : primesIn 40431 40631 = segment15_13 := by decide +kernel

private def segment15_14 : List ℕ := [40637, 40639, 40693, 40697, 40699, 40709, 40739, 40751, 40759, 40763, 40771, 40787, 40801]

private theorem segment15_14_eq : primesIn 40631 40813 = segment15_14 := by decide +kernel

private def primes15_14 : List ℕ := segment15_14

private theorem primes15_14_eq : primesIn 40631 40813 = primes15_14 :=
  segment15_14_eq

private def primes15_13 : List ℕ := segment15_13 ++ primes15_14

private theorem primes15_13_eq : primesIn 40431 40813 = primes15_13 := by
  unfold primes15_13
  exact primesIn_join_checked (a := 40431) (b := 40631) (c := 40813)
    (xs := segment15_13) (ys := primes15_14) (by decide) (by decide)
    segment15_13_eq primes15_14_eq

private def primes15_12 : List ℕ := segment15_12 ++ primes15_13

private theorem primes15_12_eq : primesIn 40231 40813 = primes15_12 := by
  unfold primes15_12
  exact primesIn_join_checked (a := 40231) (b := 40431) (c := 40813)
    (xs := segment15_12) (ys := primes15_13) (by decide) (by decide)
    segment15_12_eq primes15_13_eq

private def primes15_11 : List ℕ := segment15_11 ++ primes15_12

private theorem primes15_11_eq : primesIn 40031 40813 = primes15_11 := by
  unfold primes15_11
  exact primesIn_join_checked (a := 40031) (b := 40231) (c := 40813)
    (xs := segment15_11) (ys := primes15_12) (by decide) (by decide)
    segment15_11_eq primes15_12_eq

private def primes15_10 : List ℕ := segment15_10 ++ primes15_11

private theorem primes15_10_eq : primesIn 39831 40813 = primes15_10 := by
  unfold primes15_10
  exact primesIn_join_checked (a := 39831) (b := 40031) (c := 40813)
    (xs := segment15_10) (ys := primes15_11) (by decide) (by decide)
    segment15_10_eq primes15_11_eq

private def primes15_9 : List ℕ := segment15_9 ++ primes15_10

private theorem primes15_9_eq : primesIn 39631 40813 = primes15_9 := by
  unfold primes15_9
  exact primesIn_join_checked (a := 39631) (b := 39831) (c := 40813)
    (xs := segment15_9) (ys := primes15_10) (by decide) (by decide)
    segment15_9_eq primes15_10_eq

private def primes15_8 : List ℕ := segment15_8 ++ primes15_9

private theorem primes15_8_eq : primesIn 39431 40813 = primes15_8 := by
  unfold primes15_8
  exact primesIn_join_checked (a := 39431) (b := 39631) (c := 40813)
    (xs := segment15_8) (ys := primes15_9) (by decide) (by decide)
    segment15_8_eq primes15_9_eq

private def primes15_7 : List ℕ := segment15_7 ++ primes15_8

private theorem primes15_7_eq : primesIn 39231 40813 = primes15_7 := by
  unfold primes15_7
  exact primesIn_join_checked (a := 39231) (b := 39431) (c := 40813)
    (xs := segment15_7) (ys := primes15_8) (by decide) (by decide)
    segment15_7_eq primes15_8_eq

private def primes15_6 : List ℕ := segment15_6 ++ primes15_7

private theorem primes15_6_eq : primesIn 39031 40813 = primes15_6 := by
  unfold primes15_6
  exact primesIn_join_checked (a := 39031) (b := 39231) (c := 40813)
    (xs := segment15_6) (ys := primes15_7) (by decide) (by decide)
    segment15_6_eq primes15_7_eq

private def primes15_5 : List ℕ := segment15_5 ++ primes15_6

private theorem primes15_5_eq : primesIn 38831 40813 = primes15_5 := by
  unfold primes15_5
  exact primesIn_join_checked (a := 38831) (b := 39031) (c := 40813)
    (xs := segment15_5) (ys := primes15_6) (by decide) (by decide)
    segment15_5_eq primes15_6_eq

private def primes15_4 : List ℕ := segment15_4 ++ primes15_5

private theorem primes15_4_eq : primesIn 38631 40813 = primes15_4 := by
  unfold primes15_4
  exact primesIn_join_checked (a := 38631) (b := 38831) (c := 40813)
    (xs := segment15_4) (ys := primes15_5) (by decide) (by decide)
    segment15_4_eq primes15_5_eq

private def primes15_3 : List ℕ := segment15_3 ++ primes15_4

private theorem primes15_3_eq : primesIn 38431 40813 = primes15_3 := by
  unfold primes15_3
  exact primesIn_join_checked (a := 38431) (b := 38631) (c := 40813)
    (xs := segment15_3) (ys := primes15_4) (by decide) (by decide)
    segment15_3_eq primes15_4_eq

private def primes15_2 : List ℕ := segment15_2 ++ primes15_3

private theorem primes15_2_eq : primesIn 38231 40813 = primes15_2 := by
  unfold primes15_2
  exact primesIn_join_checked (a := 38231) (b := 38431) (c := 40813)
    (xs := segment15_2) (ys := primes15_3) (by decide) (by decide)
    segment15_2_eq primes15_3_eq

private def primes15_1 : List ℕ := segment15_1 ++ primes15_2

private theorem primes15_1_eq : primesIn 38031 40813 = primes15_1 := by
  unfold primes15_1
  exact primesIn_join_checked (a := 38031) (b := 38231) (c := 40813)
    (xs := segment15_1) (ys := primes15_2) (by decide) (by decide)
    segment15_1_eq primes15_2_eq

private def primes15_0 : List ℕ := segment15_0 ++ primes15_1

private theorem primes15_0_eq : primesIn 37831 40813 = primes15_0 := by
  unfold primes15_0
  exact primesIn_join_checked (a := 37831) (b := 38031) (c := 40813)
    (xs := segment15_0) (ys := primes15_1) (by decide) (by decide)
    segment15_0_eq primes15_1_eq

private def lengths15 : List ℕ := [1, 8, 4, 4, 1, 3, 1, 1, 2, 2, 6, 1, 3, 1, 3, 2, 5, 1, 2, 1, 1, 5, 1, 1, 4, 4, 2, 2, 3, 10, 1, 2, 1, 1, 2, 4, 1, 1, 4, 2, 2, 1, 2, 3, 7, 2, 3, 11, 2, 3, 2, 5, 1, 2, 4, 5, 2, 2, 1, 1, 3, 4, 5, 1, 3, 2, 12, 1, 2, 1, 4, 2, 3, 1, 3, 1, 3, 5, 2, 1, 3, 1, 3, 4, 1, 4, 1, 1, 5, 3, 1, 1, 4, 1, 3, 4, 1, 4, 1, 1]

theorem clusterBlock15 :
    VerifiedClusterBlock ⟨1300, 37831, some 37813⟩ ⟨1400, 40813, some 40801⟩ := by
  refine ⟨primes15_0, lengths15, primes15_0_eq, ?_, by decide +kernel⟩
  exact (encodedLengths_eq 1300 100 (by decide) (by decide +kernel)).trans (by decide +kernel)

private def segment16_0 : List ℕ := [40813, 40819, 40823, 40829, 40841, 40847, 40849, 40853, 40867, 40879, 40883, 40897, 40903, 40927, 40933, 40939, 40949, 40961, 40973, 40993, 41011]

private theorem segment16_0_eq : primesIn 40813 41013 = segment16_0 := by decide +kernel

private def segment16_1 : List ℕ := [41017, 41023, 41039, 41047, 41051, 41057, 41077, 41081, 41113, 41117, 41131, 41141, 41143, 41149, 41161, 41177, 41179, 41183, 41189, 41201, 41203]

private theorem segment16_1_eq : primesIn 41013 41213 = segment16_1 := by decide +kernel

private def segment16_2 : List ℕ := [41213, 41221, 41227, 41231, 41233, 41243, 41257, 41263, 41269, 41281, 41299, 41333, 41341, 41351, 41357, 41381, 41387, 41389, 41399, 41411]

private theorem segment16_2_eq : primesIn 41213 41413 = segment16_2 := by decide +kernel

private def segment16_3 : List ℕ := [41413, 41443, 41453, 41467, 41479, 41491, 41507, 41513, 41519, 41521, 41539, 41543, 41549, 41579, 41593, 41597, 41603, 41609, 41611]

private theorem segment16_3_eq : primesIn 41413 41613 = segment16_3 := by decide +kernel

private def segment16_4 : List ℕ := [41617, 41621, 41627, 41641, 41647, 41651, 41659, 41669, 41681, 41687, 41719, 41729, 41737, 41759, 41761, 41771, 41777, 41801, 41809]

private theorem segment16_4_eq : primesIn 41613 41813 = segment16_4 := by decide +kernel

private def segment16_5 : List ℕ := [41813, 41843, 41849, 41851, 41863, 41879, 41887, 41893, 41897, 41903, 41911, 41927, 41941, 41947, 41953, 41957, 41959, 41969, 41981, 41983, 41999]

private theorem segment16_5_eq : primesIn 41813 42013 = segment16_5 := by decide +kernel

private def segment16_6 : List ℕ := [42013, 42017, 42019, 42023, 42043, 42061, 42071, 42073, 42083, 42089, 42101, 42131, 42139, 42157, 42169, 42179, 42181, 42187, 42193, 42197, 42209]

private theorem segment16_6_eq : primesIn 42013 42213 = segment16_6 := by decide +kernel

private def segment16_7 : List ℕ := [42221, 42223, 42227, 42239, 42257, 42281, 42283, 42293, 42299, 42307, 42323, 42331, 42337, 42349, 42359, 42373, 42379, 42391, 42397, 42403, 42407, 42409]

private theorem segment16_7_eq : primesIn 42213 42413 = segment16_7 := by decide +kernel

private def segment16_8 : List ℕ := [42433, 42437, 42443, 42451, 42457, 42461, 42463, 42467, 42473, 42487, 42491, 42499, 42509, 42533, 42557, 42569, 42571, 42577, 42589, 42611]

private theorem segment16_8_eq : primesIn 42413 42613 = segment16_8 := by decide +kernel

private def segment16_9 : List ℕ := [42641, 42643, 42649, 42667, 42677, 42683, 42689, 42697, 42701, 42703, 42709, 42719, 42727, 42737, 42743, 42751, 42767, 42773, 42787, 42793, 42797]

private theorem segment16_9_eq : primesIn 42613 42813 = segment16_9 := by decide +kernel

private def segment16_10 : List ℕ := [42821, 42829, 42839, 42841, 42853, 42859, 42863, 42899, 42901, 42923, 42929, 42937, 42943, 42953, 42961, 42967, 42979, 42989, 43003]

private theorem segment16_10_eq : primesIn 42813 43013 = segment16_10 := by decide +kernel

private def segment16_11 : List ℕ := [43013, 43019, 43037, 43049, 43051, 43063, 43067, 43093, 43103, 43117, 43133, 43151, 43159, 43177, 43189, 43201, 43207]

private theorem segment16_11_eq : primesIn 43013 43213 = segment16_11 := by decide +kernel

private def segment16_12 : List ℕ := [43223, 43237, 43261, 43271, 43283, 43291, 43313, 43319, 43321, 43331, 43391, 43397, 43399, 43403, 43411]

private theorem segment16_12_eq : primesIn 43213 43413 = segment16_12 := by decide +kernel

private def segment16_13 : List ℕ := [43427, 43441, 43451, 43457, 43481, 43487, 43499, 43517, 43541, 43543, 43573, 43577, 43579, 43591, 43597, 43607, 43609]

private theorem segment16_13_eq : primesIn 43413 43613 = segment16_13 := by decide +kernel

private def segment16_14 : List ℕ := [43613]

private theorem segment16_14_eq : primesIn 43613 43627 = segment16_14 := by decide +kernel

private def primes16_14 : List ℕ := segment16_14

private theorem primes16_14_eq : primesIn 43613 43627 = primes16_14 :=
  segment16_14_eq

private def primes16_13 : List ℕ := segment16_13 ++ primes16_14

private theorem primes16_13_eq : primesIn 43413 43627 = primes16_13 := by
  unfold primes16_13
  exact primesIn_join_checked (a := 43413) (b := 43613) (c := 43627)
    (xs := segment16_13) (ys := primes16_14) (by decide) (by decide)
    segment16_13_eq primes16_14_eq

private def primes16_12 : List ℕ := segment16_12 ++ primes16_13

private theorem primes16_12_eq : primesIn 43213 43627 = primes16_12 := by
  unfold primes16_12
  exact primesIn_join_checked (a := 43213) (b := 43413) (c := 43627)
    (xs := segment16_12) (ys := primes16_13) (by decide) (by decide)
    segment16_12_eq primes16_13_eq

private def primes16_11 : List ℕ := segment16_11 ++ primes16_12

private theorem primes16_11_eq : primesIn 43013 43627 = primes16_11 := by
  unfold primes16_11
  exact primesIn_join_checked (a := 43013) (b := 43213) (c := 43627)
    (xs := segment16_11) (ys := primes16_12) (by decide) (by decide)
    segment16_11_eq primes16_12_eq

private def primes16_10 : List ℕ := segment16_10 ++ primes16_11

private theorem primes16_10_eq : primesIn 42813 43627 = primes16_10 := by
  unfold primes16_10
  exact primesIn_join_checked (a := 42813) (b := 43013) (c := 43627)
    (xs := segment16_10) (ys := primes16_11) (by decide) (by decide)
    segment16_10_eq primes16_11_eq

private def primes16_9 : List ℕ := segment16_9 ++ primes16_10

private theorem primes16_9_eq : primesIn 42613 43627 = primes16_9 := by
  unfold primes16_9
  exact primesIn_join_checked (a := 42613) (b := 42813) (c := 43627)
    (xs := segment16_9) (ys := primes16_10) (by decide) (by decide)
    segment16_9_eq primes16_10_eq

private def primes16_8 : List ℕ := segment16_8 ++ primes16_9

private theorem primes16_8_eq : primesIn 42413 43627 = primes16_8 := by
  unfold primes16_8
  exact primesIn_join_checked (a := 42413) (b := 42613) (c := 43627)
    (xs := segment16_8) (ys := primes16_9) (by decide) (by decide)
    segment16_8_eq primes16_9_eq

private def primes16_7 : List ℕ := segment16_7 ++ primes16_8

private theorem primes16_7_eq : primesIn 42213 43627 = primes16_7 := by
  unfold primes16_7
  exact primesIn_join_checked (a := 42213) (b := 42413) (c := 43627)
    (xs := segment16_7) (ys := primes16_8) (by decide) (by decide)
    segment16_7_eq primes16_8_eq

private def primes16_6 : List ℕ := segment16_6 ++ primes16_7

private theorem primes16_6_eq : primesIn 42013 43627 = primes16_6 := by
  unfold primes16_6
  exact primesIn_join_checked (a := 42013) (b := 42213) (c := 43627)
    (xs := segment16_6) (ys := primes16_7) (by decide) (by decide)
    segment16_6_eq primes16_7_eq

private def primes16_5 : List ℕ := segment16_5 ++ primes16_6

private theorem primes16_5_eq : primesIn 41813 43627 = primes16_5 := by
  unfold primes16_5
  exact primesIn_join_checked (a := 41813) (b := 42013) (c := 43627)
    (xs := segment16_5) (ys := primes16_6) (by decide) (by decide)
    segment16_5_eq primes16_6_eq

private def primes16_4 : List ℕ := segment16_4 ++ primes16_5

private theorem primes16_4_eq : primesIn 41613 43627 = primes16_4 := by
  unfold primes16_4
  exact primesIn_join_checked (a := 41613) (b := 41813) (c := 43627)
    (xs := segment16_4) (ys := primes16_5) (by decide) (by decide)
    segment16_4_eq primes16_5_eq

private def primes16_3 : List ℕ := segment16_3 ++ primes16_4

private theorem primes16_3_eq : primesIn 41413 43627 = primes16_3 := by
  unfold primes16_3
  exact primesIn_join_checked (a := 41413) (b := 41613) (c := 43627)
    (xs := segment16_3) (ys := primes16_4) (by decide) (by decide)
    segment16_3_eq primes16_4_eq

private def primes16_2 : List ℕ := segment16_2 ++ primes16_3

private theorem primes16_2_eq : primesIn 41213 43627 = primes16_2 := by
  unfold primes16_2
  exact primesIn_join_checked (a := 41213) (b := 41413) (c := 43627)
    (xs := segment16_2) (ys := primes16_3) (by decide) (by decide)
    segment16_2_eq primes16_3_eq

private def primes16_1 : List ℕ := segment16_1 ++ primes16_2

private theorem primes16_1_eq : primesIn 41013 43627 = primes16_1 := by
  unfold primes16_1
  exact primesIn_join_checked (a := 41013) (b := 41213) (c := 43627)
    (xs := segment16_1) (ys := primes16_2) (by decide) (by decide)
    segment16_1_eq primes16_2_eq

private def primes16_0 : List ℕ := segment16_0 ++ primes16_1

private theorem primes16_0_eq : primesIn 40813 43627 = primes16_0 := by
  unfold primes16_0
  exact primesIn_join_checked (a := 40813) (b := 41013) (c := 43627)
    (xs := segment16_0) (ys := primes16_1) (by decide) (by decide)
    segment16_0_eq primes16_1_eq

private def lengths16 : List ℕ := [4, 4, 1, 2, 2, 4, 1, 1, 1, 3, 4, 2, 2, 4, 1, 4, 8, 3, 1, 1, 4, 4, 2, 2, 1, 1, 1, 4, 3, 1, 8, 5, 2, 3, 4, 3, 3, 1, 6, 1, 6, 2, 1, 4, 1, 5, 1, 2, 1, 6, 1, 3, 1, 1, 5, 3, 2, 2, 5, 9, 4, 1, 1, 3, 1, 1, 3, 13, 2, 3, 4, 3, 2, 7, 2, 3, 1, 2, 2, 2, 1, 1, 2, 1, 1, 2, 1, 1, 2, 2, 4, 5, 1, 3, 2, 1, 1, 2, 3, 5]

theorem clusterBlock16 :
    VerifiedClusterBlock ⟨1400, 40813, some 40801⟩ ⟨1500, 43627, some 43613⟩ := by
  refine ⟨primes16_0, lengths16, primes16_0_eq, ?_, by decide +kernel⟩
  exact (encodedLengths_eq 1400 100 (by decide) (by decide +kernel)).trans (by decide +kernel)

private def segment17_0 : List ℕ := [43627, 43633, 43649, 43651, 43661, 43669, 43691, 43711, 43717, 43721, 43753, 43759, 43777, 43781, 43783, 43787, 43789, 43793, 43801]

private theorem segment17_0_eq : primesIn 43627 43827 = segment17_0 := by decide +kernel

private def segment17_1 : List ℕ := [43853, 43867, 43889, 43891, 43913, 43933, 43943, 43951, 43961, 43963, 43969, 43973, 43987, 43991, 43997, 44017, 44021]

private theorem segment17_1_eq : primesIn 43827 44027 = segment17_1 := by decide +kernel

private def segment17_2 : List ℕ := [44027, 44029, 44041, 44053, 44059, 44071, 44087, 44089, 44101, 44111, 44119, 44123, 44129, 44131, 44159, 44171, 44179, 44189, 44201, 44203, 44207, 44221]

private theorem segment17_2_eq : primesIn 44027 44227 = segment17_2 := by decide +kernel

private def segment17_3 : List ℕ := [44249, 44257, 44263, 44267, 44269, 44273, 44279, 44281, 44293, 44351, 44357, 44371, 44381, 44383, 44389, 44417]

private theorem segment17_3_eq : primesIn 44227 44427 = segment17_3 := by decide +kernel

private def segment17_4 : List ℕ := [44449, 44453, 44483, 44491, 44497, 44501, 44507, 44519, 44531, 44533, 44537, 44543, 44549, 44563, 44579, 44587, 44617, 44621, 44623]

private theorem segment17_4_eq : primesIn 44427 44627 = segment17_4 := by decide +kernel

private def segment17_5 : List ℕ := [44633, 44641, 44647, 44651, 44657, 44683, 44687, 44699, 44701, 44711, 44729, 44741, 44753, 44771, 44773, 44777, 44789, 44797, 44809, 44819]

private theorem segment17_5_eq : primesIn 44627 44827 = segment17_5 := by decide +kernel

private def segment17_6 : List ℕ := [44839, 44843, 44851, 44867, 44879, 44887, 44893, 44909, 44917, 44927, 44939, 44953, 44959, 44963, 44971, 44983, 44987, 45007, 45013]

private theorem segment17_6_eq : primesIn 44827 45027 = segment17_6 := by decide +kernel

private def segment17_7 : List ℕ := [45053, 45061, 45077, 45083, 45119, 45121, 45127, 45131, 45137, 45139, 45161, 45179, 45181, 45191, 45197]

private theorem segment17_7_eq : primesIn 45027 45227 = segment17_7 := by decide +kernel

private def segment17_8 : List ℕ := [45233, 45247, 45259, 45263, 45281, 45289, 45293, 45307, 45317, 45319, 45329, 45337, 45341, 45343, 45361, 45377, 45389, 45403, 45413]

private theorem segment17_8_eq : primesIn 45227 45427 = segment17_8 := by decide +kernel

private def segment17_9 : List ℕ := [45427, 45433, 45439, 45481, 45491, 45497, 45503, 45523, 45533, 45541, 45553, 45557, 45569, 45587, 45589, 45599, 45613]

private theorem segment17_9_eq : primesIn 45427 45627 = segment17_9 := by decide +kernel

private def segment17_10 : List ℕ := [45631, 45641, 45659, 45667, 45673, 45677, 45691, 45697, 45707, 45737, 45751, 45757, 45763, 45767, 45779, 45817, 45821, 45823]

private theorem segment17_10_eq : primesIn 45627 45827 = segment17_10 := by decide +kernel

private def segment17_11 : List ℕ := [45827, 45833, 45841, 45853, 45863, 45869, 45887, 45893, 45943, 45949, 45953, 45959, 45971, 45979, 45989, 46021]

private theorem segment17_11_eq : primesIn 45827 46027 = segment17_11 := by decide +kernel

private def segment17_12 : List ℕ := [46027, 46049, 46051, 46061, 46073, 46091, 46093, 46099, 46103, 46133, 46141, 46147, 46153, 46171, 46181, 46183, 46187, 46199, 46219]

private theorem segment17_12_eq : primesIn 46027 46227 = segment17_12 := by decide +kernel

private def segment17_13 : List ℕ := [46229, 46237, 46261, 46271, 46273, 46279, 46301, 46307, 46309, 46327, 46337, 46349, 46351, 46381, 46399, 46411]

private theorem segment17_13_eq : primesIn 46227 46427 = segment17_13 := by decide +kernel

private def segment17_14 : List ℕ := [46439, 46441, 46447, 46451, 46457, 46471, 46477, 46489, 46499, 46507, 46511]

private theorem segment17_14_eq : primesIn 46427 46523 = segment17_14 := by decide +kernel

private def primes17_14 : List ℕ := segment17_14

private theorem primes17_14_eq : primesIn 46427 46523 = primes17_14 :=
  segment17_14_eq

private def primes17_13 : List ℕ := segment17_13 ++ primes17_14

private theorem primes17_13_eq : primesIn 46227 46523 = primes17_13 := by
  unfold primes17_13
  exact primesIn_join_checked (a := 46227) (b := 46427) (c := 46523)
    (xs := segment17_13) (ys := primes17_14) (by decide) (by decide)
    segment17_13_eq primes17_14_eq

private def primes17_12 : List ℕ := segment17_12 ++ primes17_13

private theorem primes17_12_eq : primesIn 46027 46523 = primes17_12 := by
  unfold primes17_12
  exact primesIn_join_checked (a := 46027) (b := 46227) (c := 46523)
    (xs := segment17_12) (ys := primes17_13) (by decide) (by decide)
    segment17_12_eq primes17_13_eq

private def primes17_11 : List ℕ := segment17_11 ++ primes17_12

private theorem primes17_11_eq : primesIn 45827 46523 = primes17_11 := by
  unfold primes17_11
  exact primesIn_join_checked (a := 45827) (b := 46027) (c := 46523)
    (xs := segment17_11) (ys := primes17_12) (by decide) (by decide)
    segment17_11_eq primes17_12_eq

private def primes17_10 : List ℕ := segment17_10 ++ primes17_11

private theorem primes17_10_eq : primesIn 45627 46523 = primes17_10 := by
  unfold primes17_10
  exact primesIn_join_checked (a := 45627) (b := 45827) (c := 46523)
    (xs := segment17_10) (ys := primes17_11) (by decide) (by decide)
    segment17_10_eq primes17_11_eq

private def primes17_9 : List ℕ := segment17_9 ++ primes17_10

private theorem primes17_9_eq : primesIn 45427 46523 = primes17_9 := by
  unfold primes17_9
  exact primesIn_join_checked (a := 45427) (b := 45627) (c := 46523)
    (xs := segment17_9) (ys := primes17_10) (by decide) (by decide)
    segment17_9_eq primes17_10_eq

private def primes17_8 : List ℕ := segment17_8 ++ primes17_9

private theorem primes17_8_eq : primesIn 45227 46523 = primes17_8 := by
  unfold primes17_8
  exact primesIn_join_checked (a := 45227) (b := 45427) (c := 46523)
    (xs := segment17_8) (ys := primes17_9) (by decide) (by decide)
    segment17_8_eq primes17_9_eq

private def primes17_7 : List ℕ := segment17_7 ++ primes17_8

private theorem primes17_7_eq : primesIn 45027 46523 = primes17_7 := by
  unfold primes17_7
  exact primesIn_join_checked (a := 45027) (b := 45227) (c := 46523)
    (xs := segment17_7) (ys := primes17_8) (by decide) (by decide)
    segment17_7_eq primes17_8_eq

private def primes17_6 : List ℕ := segment17_6 ++ primes17_7

private theorem primes17_6_eq : primesIn 44827 46523 = primes17_6 := by
  unfold primes17_6
  exact primesIn_join_checked (a := 44827) (b := 45027) (c := 46523)
    (xs := segment17_6) (ys := primes17_7) (by decide) (by decide)
    segment17_6_eq primes17_7_eq

private def primes17_5 : List ℕ := segment17_5 ++ primes17_6

private theorem primes17_5_eq : primesIn 44627 46523 = primes17_5 := by
  unfold primes17_5
  exact primesIn_join_checked (a := 44627) (b := 44827) (c := 46523)
    (xs := segment17_5) (ys := primes17_6) (by decide) (by decide)
    segment17_5_eq primes17_6_eq

private def primes17_4 : List ℕ := segment17_4 ++ primes17_5

private theorem primes17_4_eq : primesIn 44427 46523 = primes17_4 := by
  unfold primes17_4
  exact primesIn_join_checked (a := 44427) (b := 44627) (c := 46523)
    (xs := segment17_4) (ys := primes17_5) (by decide) (by decide)
    segment17_4_eq primes17_5_eq

private def primes17_3 : List ℕ := segment17_3 ++ primes17_4

private theorem primes17_3_eq : primesIn 44227 46523 = primes17_3 := by
  unfold primes17_3
  exact primesIn_join_checked (a := 44227) (b := 44427) (c := 46523)
    (xs := segment17_3) (ys := primes17_4) (by decide) (by decide)
    segment17_3_eq primes17_4_eq

private def primes17_2 : List ℕ := segment17_2 ++ primes17_3

private theorem primes17_2_eq : primesIn 44027 46523 = primes17_2 := by
  unfold primes17_2
  exact primesIn_join_checked (a := 44027) (b := 44227) (c := 46523)
    (xs := segment17_2) (ys := primes17_3) (by decide) (by decide)
    segment17_2_eq primes17_3_eq

private def primes17_1 : List ℕ := segment17_1 ++ primes17_2

private theorem primes17_1_eq : primesIn 43827 46523 = primes17_1 := by
  unfold primes17_1
  exact primesIn_join_checked (a := 43827) (b := 44027) (c := 46523)
    (xs := segment17_1) (ys := primes17_2) (by decide) (by decide)
    segment17_1_eq primes17_2_eq

private def primes17_0 : List ℕ := segment17_0 ++ primes17_1

private theorem primes17_0_eq : primesIn 43627 46523 = primes17_0 := by
  unfold primes17_0
  exact primesIn_join_checked (a := 43627) (b := 43827) (c := 46523)
    (xs := segment17_0) (ys := primes17_1) (by decide) (by decide)
    segment17_0_eq primes17_1_eq

private def lengths17 : List ℕ := [2, 4, 1, 3, 2, 7, 1, 1, 2, 1, 7, 3, 4, 1, 2, 1, 2, 6, 1, 3, 3, 1, 8, 1, 2, 4, 1, 2, 5, 1, 5, 1, 2, 8, 2, 3, 1, 1, 1, 3, 2, 2, 3, 1, 3, 3, 1, 4, 2, 2, 2, 2, 6, 1, 4, 1, 1, 2, 3, 7, 1, 1, 1, 2, 3, 4, 3, 2, 1, 3, 1, 2, 4, 3, 1, 4, 1, 6, 3, 2, 4, 3, 2, 3, 1, 4, 4, 4, 1, 3, 4, 3, 2, 2, 1, 1, 1, 5, 2, 4]

theorem clusterBlock17 :
    VerifiedClusterBlock ⟨1500, 43627, some 43613⟩ ⟨1600, 46523, some 46511⟩ := by
  refine ⟨primes17_0, lengths17, primes17_0_eq, ?_, by decide +kernel⟩
  exact (encodedLengths_eq 1500 100 (by decide) (by decide +kernel)).trans (by decide +kernel)

private def segment18_0 : List ℕ := [46523, 46549, 46559, 46567, 46573, 46589, 46591, 46601, 46619, 46633, 46639, 46643, 46649, 46663, 46679, 46681, 46687, 46691, 46703]

private theorem segment18_0_eq : primesIn 46523 46723 = segment18_0 := by decide +kernel

private def segment18_1 : List ℕ := [46723, 46727, 46747, 46751, 46757, 46769, 46771, 46807, 46811, 46817, 46819, 46829, 46831, 46853, 46861, 46867, 46877, 46889, 46901, 46919]

private theorem segment18_1_eq : primesIn 46723 46923 = segment18_1 := by decide +kernel

private def segment18_2 : List ℕ := [46933, 46957, 46993, 46997, 47017, 47041, 47051, 47057, 47059, 47087, 47093, 47111, 47119]

private theorem segment18_2_eq : primesIn 46923 47123 = segment18_2 := by decide +kernel

private def segment18_3 : List ℕ := [47123, 47129, 47137, 47143, 47147, 47149, 47161, 47189, 47207, 47221, 47237, 47251, 47269, 47279, 47287, 47293, 47297, 47303, 47309, 47317]

private theorem segment18_3_eq : primesIn 47123 47323 = segment18_3 := by decide +kernel

private def segment18_4 : List ℕ := [47339, 47351, 47353, 47363, 47381, 47387, 47389, 47407, 47417, 47419, 47431, 47441, 47459, 47491, 47497, 47501, 47507, 47513, 47521]

private theorem segment18_4_eq : primesIn 47323 47523 = segment18_4 := by decide +kernel

private def segment18_5 : List ℕ := [47527, 47533, 47543, 47563, 47569, 47581, 47591, 47599, 47609, 47623, 47629, 47639, 47653, 47657, 47659, 47681, 47699, 47701, 47711, 47713, 47717]

private theorem segment18_5_eq : primesIn 47523 47723 = segment18_5 := by decide +kernel

private def segment18_6 : List ℕ := [47737, 47741, 47743, 47777, 47779, 47791, 47797, 47807, 47809, 47819, 47837, 47843, 47857, 47869, 47881, 47903, 47911, 47917]

private theorem segment18_6_eq : primesIn 47723 47923 = segment18_6 := by decide +kernel

private def segment18_7 : List ℕ := [47933, 47939, 47947, 47951, 47963, 47969, 47977, 47981, 48017, 48023, 48029, 48049, 48073, 48079, 48091, 48109, 48119, 48121]

private theorem segment18_7_eq : primesIn 47923 48123 = segment18_7 := by decide +kernel

private def segment18_8 : List ℕ := [48131, 48157, 48163, 48179, 48187, 48193, 48197, 48221, 48239, 48247, 48259, 48271, 48281, 48299, 48311, 48313]

private theorem segment18_8_eq : primesIn 48123 48323 = segment18_8 := by decide +kernel

private def segment18_9 : List ℕ := [48337, 48341, 48353, 48371, 48383, 48397, 48407, 48409, 48413, 48437, 48449, 48463, 48473, 48479, 48481, 48487, 48491, 48497]

private theorem segment18_9_eq : primesIn 48323 48523 = segment18_9 := by decide +kernel

private def segment18_10 : List ℕ := [48523, 48527, 48533, 48539, 48541, 48563, 48571, 48589, 48593, 48611, 48619, 48623, 48647, 48649, 48661, 48673, 48677, 48679]

private theorem segment18_10_eq : primesIn 48523 48723 = segment18_10 := by decide +kernel

private def segment18_11 : List ℕ := [48731, 48733, 48751, 48757, 48761, 48767, 48779, 48781, 48787, 48799, 48809, 48817, 48821, 48823, 48847, 48857, 48859, 48869, 48871, 48883, 48889, 48907]

private theorem segment18_11_eq : primesIn 48723 48923 = segment18_11 := by decide +kernel

private def segment18_12 : List ℕ := [48947, 48953, 48973, 48989, 48991, 49003, 49009, 49019, 49031, 49033, 49037, 49043, 49057, 49069, 49081, 49103, 49109, 49117, 49121]

private theorem segment18_12_eq : primesIn 48923 49123 = segment18_12 := by decide +kernel

private def segment18_13 : List ℕ := [49123, 49139, 49157, 49169, 49171, 49177]

private theorem segment18_13_eq : primesIn 49123 49193 = segment18_13 := by decide +kernel

private def primes18_13 : List ℕ := segment18_13

private theorem primes18_13_eq : primesIn 49123 49193 = primes18_13 :=
  segment18_13_eq

private def primes18_12 : List ℕ := segment18_12 ++ primes18_13

private theorem primes18_12_eq : primesIn 48923 49193 = primes18_12 := by
  unfold primes18_12
  exact primesIn_join_checked (a := 48923) (b := 49123) (c := 49193)
    (xs := segment18_12) (ys := primes18_13) (by decide) (by decide)
    segment18_12_eq primes18_13_eq

private def primes18_11 : List ℕ := segment18_11 ++ primes18_12

private theorem primes18_11_eq : primesIn 48723 49193 = primes18_11 := by
  unfold primes18_11
  exact primesIn_join_checked (a := 48723) (b := 48923) (c := 49193)
    (xs := segment18_11) (ys := primes18_12) (by decide) (by decide)
    segment18_11_eq primes18_12_eq

private def primes18_10 : List ℕ := segment18_10 ++ primes18_11

private theorem primes18_10_eq : primesIn 48523 49193 = primes18_10 := by
  unfold primes18_10
  exact primesIn_join_checked (a := 48523) (b := 48723) (c := 49193)
    (xs := segment18_10) (ys := primes18_11) (by decide) (by decide)
    segment18_10_eq primes18_11_eq

private def primes18_9 : List ℕ := segment18_9 ++ primes18_10

private theorem primes18_9_eq : primesIn 48323 49193 = primes18_9 := by
  unfold primes18_9
  exact primesIn_join_checked (a := 48323) (b := 48523) (c := 49193)
    (xs := segment18_9) (ys := primes18_10) (by decide) (by decide)
    segment18_9_eq primes18_10_eq

private def primes18_8 : List ℕ := segment18_8 ++ primes18_9

private theorem primes18_8_eq : primesIn 48123 49193 = primes18_8 := by
  unfold primes18_8
  exact primesIn_join_checked (a := 48123) (b := 48323) (c := 49193)
    (xs := segment18_8) (ys := primes18_9) (by decide) (by decide)
    segment18_8_eq primes18_9_eq

private def primes18_7 : List ℕ := segment18_7 ++ primes18_8

private theorem primes18_7_eq : primesIn 47923 49193 = primes18_7 := by
  unfold primes18_7
  exact primesIn_join_checked (a := 47923) (b := 48123) (c := 49193)
    (xs := segment18_7) (ys := primes18_8) (by decide) (by decide)
    segment18_7_eq primes18_8_eq

private def primes18_6 : List ℕ := segment18_6 ++ primes18_7

private theorem primes18_6_eq : primesIn 47723 49193 = primes18_6 := by
  unfold primes18_6
  exact primesIn_join_checked (a := 47723) (b := 47923) (c := 49193)
    (xs := segment18_6) (ys := primes18_7) (by decide) (by decide)
    segment18_6_eq primes18_7_eq

private def primes18_5 : List ℕ := segment18_5 ++ primes18_6

private theorem primes18_5_eq : primesIn 47523 49193 = primes18_5 := by
  unfold primes18_5
  exact primesIn_join_checked (a := 47523) (b := 47723) (c := 49193)
    (xs := segment18_5) (ys := primes18_6) (by decide) (by decide)
    segment18_5_eq primes18_6_eq

private def primes18_4 : List ℕ := segment18_4 ++ primes18_5

private theorem primes18_4_eq : primesIn 47323 49193 = primes18_4 := by
  unfold primes18_4
  exact primesIn_join_checked (a := 47323) (b := 47523) (c := 49193)
    (xs := segment18_4) (ys := primes18_5) (by decide) (by decide)
    segment18_4_eq primes18_5_eq

private def primes18_3 : List ℕ := segment18_3 ++ primes18_4

private theorem primes18_3_eq : primesIn 47123 49193 = primes18_3 := by
  unfold primes18_3
  exact primesIn_join_checked (a := 47123) (b := 47323) (c := 49193)
    (xs := segment18_3) (ys := primes18_4) (by decide) (by decide)
    segment18_3_eq primes18_4_eq

private def primes18_2 : List ℕ := segment18_2 ++ primes18_3

private theorem primes18_2_eq : primesIn 46923 49193 = primes18_2 := by
  unfold primes18_2
  exact primesIn_join_checked (a := 46923) (b := 47123) (c := 49193)
    (xs := segment18_2) (ys := primes18_3) (by decide) (by decide)
    segment18_2_eq primes18_3_eq

private def primes18_1 : List ℕ := segment18_1 ++ primes18_2

private theorem primes18_1_eq : primesIn 46723 49193 = primes18_1 := by
  unfold primes18_1
  exact primesIn_join_checked (a := 46723) (b := 46923) (c := 49193)
    (xs := segment18_1) (ys := primes18_2) (by decide) (by decide)
    segment18_1_eq primes18_2_eq

private def primes18_0 : List ℕ := segment18_0 ++ primes18_1

private theorem primes18_0_eq : primesIn 46523 49193 = primes18_0 := by
  unfold primes18_0
  exact primesIn_join_checked (a := 46523) (b := 46723) (c := 49193)
    (xs := segment18_0) (ys := primes18_1) (by decide) (by decide)
    segment18_0_eq primes18_1_eq

private def lengths18 : List ℕ := [1, 4, 3, 1, 4, 1, 4, 1, 2, 3, 2, 6, 4, 1, 1, 1, 1, 1, 2, 1, 4, 2, 8, 1, 1, 1, 1, 1, 1, 8, 1, 3, 3, 3, 2, 1, 9, 2, 4, 3, 3, 1, 5, 3, 2, 5, 2, 1, 1, 1, 3, 4, 4, 3, 1, 2, 1, 4, 2, 4, 1, 2, 1, 2, 1, 2, 2, 1, 1, 1, 4, 1, 1, 7, 5, 2, 2, 3, 2, 1, 3, 2, 4, 3, 5, 5, 2, 1, 2, 1, 2, 3, 4, 1, 1, 1, 5, 1, 1, 3]

theorem clusterBlock18 :
    VerifiedClusterBlock ⟨1600, 46523, some 46511⟩ ⟨1700, 49193, some 49177⟩ := by
  refine ⟨primes18_0, lengths18, primes18_0_eq, ?_, by decide +kernel⟩
  exact (encodedLengths_eq 1600 100 (by decide) (by decide +kernel)).trans (by decide +kernel)

private def segment19_0 : List ℕ := [49193, 49199, 49201, 49207, 49211, 49223, 49253, 49261, 49277, 49279, 49297, 49307, 49331, 49333, 49339, 49363, 49367, 49369, 49391]

private theorem segment19_0_eq : primesIn 49193 49393 = segment19_0 := by decide +kernel

private def segment19_1 : List ℕ := [49393, 49409, 49411, 49417, 49429, 49433, 49451, 49459, 49463, 49477, 49481, 49499, 49523, 49529, 49531, 49537, 49547, 49549, 49559]

private theorem segment19_1_eq : primesIn 49393 49593 = segment19_1 := by decide +kernel

private def segment19_2 : List ℕ := [49597, 49603, 49613, 49627, 49633, 49639, 49663, 49667, 49669, 49681, 49697, 49711, 49727, 49739, 49741, 49747, 49757, 49783, 49787, 49789]

private theorem segment19_2_eq : primesIn 49593 49793 = segment19_2 := by decide +kernel

private def segment19_3 : List ℕ := [49801, 49807, 49811, 49823, 49831, 49843, 49853, 49871, 49877, 49891, 49919, 49921, 49927, 49937, 49939, 49943, 49957, 49991]

private theorem segment19_3_eq : primesIn 49793 49993 = segment19_3 := by decide +kernel

private def segment19_4 : List ℕ := [49993, 49999, 50021, 50023, 50033, 50047, 50051, 50053, 50069, 50077, 50087, 50093, 50101, 50111, 50119, 50123, 50129, 50131, 50147, 50153, 50159, 50177]

private theorem segment19_4_eq : primesIn 49993 50193 = segment19_4 := by decide +kernel

private def segment19_5 : List ℕ := [50207, 50221, 50227, 50231, 50261, 50263, 50273, 50287, 50291, 50311, 50321, 50329, 50333, 50341, 50359, 50363, 50377, 50383, 50387]

private theorem segment19_5_eq : primesIn 50193 50393 = segment19_5 := by decide +kernel

private def segment19_6 : List ℕ := [50411, 50417, 50423, 50441, 50459, 50461, 50497, 50503, 50513, 50527, 50539, 50543, 50549, 50551, 50581, 50587, 50591]

private theorem segment19_6_eq : primesIn 50393 50593 = segment19_6 := by decide +kernel

private def segment19_7 : List ℕ := [50593, 50599, 50627, 50647, 50651, 50671, 50683, 50707, 50723, 50741, 50753, 50767, 50773, 50777, 50789]

private theorem segment19_7_eq : primesIn 50593 50793 = segment19_7 := by decide +kernel

private def segment19_8 : List ℕ := [50821, 50833, 50839, 50849, 50857, 50867, 50873, 50891, 50893, 50909, 50923, 50929, 50951, 50957, 50969, 50971, 50989]

private theorem segment19_8_eq : primesIn 50793 50993 = segment19_8 := by decide +kernel

private def segment19_9 : List ℕ := [50993, 51001, 51031, 51043, 51047, 51059, 51061, 51071, 51109, 51131, 51133, 51137, 51151, 51157, 51169]

private theorem segment19_9_eq : primesIn 50993 51193 = segment19_9 := by decide +kernel

private def segment19_10 : List ℕ := [51193, 51197, 51199, 51203, 51217, 51229, 51239, 51241, 51257, 51263, 51283, 51287, 51307, 51329, 51341, 51343, 51347, 51349, 51361, 51383]

private theorem segment19_10_eq : primesIn 51193 51393 = segment19_10 := by decide +kernel

private def segment19_11 : List ℕ := [51407, 51413, 51419, 51421, 51427, 51431, 51437, 51439, 51449, 51461, 51473, 51479, 51481, 51487, 51503, 51511, 51517, 51521, 51539, 51551, 51563, 51577, 51581]

private theorem segment19_11_eq : primesIn 51393 51593 = segment19_11 := by decide +kernel

private def segment19_12 : List ℕ := [51593, 51599, 51607, 51613, 51631, 51637, 51647, 51659, 51673, 51679, 51683, 51691, 51713, 51719, 51721, 51749, 51767, 51769]

private theorem segment19_12_eq : primesIn 51593 51787 = segment19_12 := by decide +kernel

private def primes19_12 : List ℕ := segment19_12

private theorem primes19_12_eq : primesIn 51593 51787 = primes19_12 :=
  segment19_12_eq

private def primes19_11 : List ℕ := segment19_11 ++ primes19_12

private theorem primes19_11_eq : primesIn 51393 51787 = primes19_11 := by
  unfold primes19_11
  exact primesIn_join_checked (a := 51393) (b := 51593) (c := 51787)
    (xs := segment19_11) (ys := primes19_12) (by decide) (by decide)
    segment19_11_eq primes19_12_eq

private def primes19_10 : List ℕ := segment19_10 ++ primes19_11

private theorem primes19_10_eq : primesIn 51193 51787 = primes19_10 := by
  unfold primes19_10
  exact primesIn_join_checked (a := 51193) (b := 51393) (c := 51787)
    (xs := segment19_10) (ys := primes19_11) (by decide) (by decide)
    segment19_10_eq primes19_11_eq

private def primes19_9 : List ℕ := segment19_9 ++ primes19_10

private theorem primes19_9_eq : primesIn 50993 51787 = primes19_9 := by
  unfold primes19_9
  exact primesIn_join_checked (a := 50993) (b := 51193) (c := 51787)
    (xs := segment19_9) (ys := primes19_10) (by decide) (by decide)
    segment19_9_eq primes19_10_eq

private def primes19_8 : List ℕ := segment19_8 ++ primes19_9

private theorem primes19_8_eq : primesIn 50793 51787 = primes19_8 := by
  unfold primes19_8
  exact primesIn_join_checked (a := 50793) (b := 50993) (c := 51787)
    (xs := segment19_8) (ys := primes19_9) (by decide) (by decide)
    segment19_8_eq primes19_9_eq

private def primes19_7 : List ℕ := segment19_7 ++ primes19_8

private theorem primes19_7_eq : primesIn 50593 51787 = primes19_7 := by
  unfold primes19_7
  exact primesIn_join_checked (a := 50593) (b := 50793) (c := 51787)
    (xs := segment19_7) (ys := primes19_8) (by decide) (by decide)
    segment19_7_eq primes19_8_eq

private def primes19_6 : List ℕ := segment19_6 ++ primes19_7

private theorem primes19_6_eq : primesIn 50393 51787 = primes19_6 := by
  unfold primes19_6
  exact primesIn_join_checked (a := 50393) (b := 50593) (c := 51787)
    (xs := segment19_6) (ys := primes19_7) (by decide) (by decide)
    segment19_6_eq primes19_7_eq

private def primes19_5 : List ℕ := segment19_5 ++ primes19_6

private theorem primes19_5_eq : primesIn 50193 51787 = primes19_5 := by
  unfold primes19_5
  exact primesIn_join_checked (a := 50193) (b := 50393) (c := 51787)
    (xs := segment19_5) (ys := primes19_6) (by decide) (by decide)
    segment19_5_eq primes19_6_eq

private def primes19_4 : List ℕ := segment19_4 ++ primes19_5

private theorem primes19_4_eq : primesIn 49993 51787 = primes19_4 := by
  unfold primes19_4
  exact primesIn_join_checked (a := 49993) (b := 50193) (c := 51787)
    (xs := segment19_4) (ys := primes19_5) (by decide) (by decide)
    segment19_4_eq primes19_5_eq

private def primes19_3 : List ℕ := segment19_3 ++ primes19_4

private theorem primes19_3_eq : primesIn 49793 51787 = primes19_3 := by
  unfold primes19_3
  exact primesIn_join_checked (a := 49793) (b := 49993) (c := 51787)
    (xs := segment19_3) (ys := primes19_4) (by decide) (by decide)
    segment19_3_eq primes19_4_eq

private def primes19_2 : List ℕ := segment19_2 ++ primes19_3

private theorem primes19_2_eq : primesIn 49593 51787 = primes19_2 := by
  unfold primes19_2
  exact primesIn_join_checked (a := 49593) (b := 49793) (c := 51787)
    (xs := segment19_2) (ys := primes19_3) (by decide) (by decide)
    segment19_2_eq primes19_3_eq

private def primes19_1 : List ℕ := segment19_1 ++ primes19_2

private theorem primes19_1_eq : primesIn 49393 51787 = primes19_1 := by
  unfold primes19_1
  exact primesIn_join_checked (a := 49393) (b := 49593) (c := 51787)
    (xs := segment19_1) (ys := primes19_2) (by decide) (by decide)
    segment19_1_eq primes19_2_eq

private def primes19_0 : List ℕ := segment19_0 ++ primes19_1

private theorem primes19_0_eq : primesIn 49193 51787 = primes19_0 := by
  unfold primes19_0
  exact primesIn_join_checked (a := 49193) (b := 49393) (c := 51787)
    (xs := segment19_0) (ys := primes19_1) (by decide) (by decide)
    segment19_0_eq primes19_1_eq

private def lengths19 : List ℕ := [5, 1, 2, 2, 2, 3, 3, 2, 3, 2, 3, 2, 1, 7, 3, 3, 3, 1, 1, 1, 1, 4, 3, 3, 2, 2, 2, 1, 6, 1, 3, 3, 3, 10, 3, 1, 1, 3, 3, 2, 5, 2, 3, 3, 1, 2, 3, 1, 4, 5, 1, 2, 1, 1, 1, 1, 1, 1, 3, 1, 1, 6, 2, 1, 2, 2, 2, 3, 1, 2, 3, 1, 3, 2, 1, 4, 1, 3, 2, 2, 1, 1, 4, 1, 1, 9, 1, 4, 4, 1, 1, 1, 2, 4, 3, 1, 4, 3, 1, 2]

theorem clusterBlock19 :
    VerifiedClusterBlock ⟨1700, 49193, some 49177⟩ ⟨1800, 51787, some 51769⟩ := by
  refine ⟨primes19_0, lengths19, primes19_0_eq, ?_, by decide +kernel⟩
  exact (encodedLengths_eq 1700 100 (by decide) (by decide +kernel)).trans (by decide +kernel)
