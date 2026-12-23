import Blocks

private def segment85_0 : List ℕ := [232303, 232307, 232333, 232357, 232363, 232367, 232381, 232391, 232409, 232411, 232417, 232433, 232439, 232451, 232457, 232459, 232487, 232499]

private theorem segment85_0_eq : primesIn 232303 232503 = segment85_0 := by decide +kernel

private def segment85_1 : List ℕ := [232513, 232523, 232549, 232567, 232571, 232591, 232597, 232607, 232621, 232633, 232643, 232663, 232669, 232681, 232699]

private theorem segment85_1_eq : primesIn 232503 232703 = segment85_1 := by decide +kernel

private def segment85_2 : List ℕ := [232709, 232711, 232741, 232751, 232753, 232777, 232801, 232811, 232819, 232823, 232847, 232853, 232861, 232871, 232877, 232891, 232901]

private theorem segment85_2_eq : primesIn 232703 232903 = segment85_2 := by decide +kernel

private def segment85_3 : List ℕ := [232907, 232919, 232937, 232961, 232963, 232987, 233021, 233069, 233071, 233083]

private theorem segment85_3_eq : primesIn 232903 233103 = segment85_3 := by decide +kernel

private def segment85_4 : List ℕ := [233113, 233117, 233141, 233143, 233159, 233161, 233173, 233183, 233201, 233221, 233231, 233239, 233251, 233267, 233279, 233293, 233297]

private theorem segment85_4_eq : primesIn 233103 233303 = segment85_4 := by decide +kernel

private def segment85_5 : List ℕ := [233323, 233327, 233329, 233341, 233347, 233353, 233357, 233371, 233407, 233417, 233419, 233423, 233437, 233477, 233489]

private theorem segment85_5_eq : primesIn 233303 233503 = segment85_5 := by decide +kernel

private def segment85_6 : List ℕ := [233509, 233549, 233551, 233557, 233591, 233599, 233609, 233617, 233621, 233641, 233663, 233669, 233683, 233687, 233689, 233693]

private theorem segment85_6_eq : primesIn 233503 233703 = segment85_6 := by decide +kernel

private def segment85_7 : List ℕ := [233713, 233743, 233747, 233759, 233777, 233837, 233851, 233861, 233879, 233881]

private theorem segment85_7_eq : primesIn 233703 233903 = segment85_7 := by decide +kernel

private def segment85_8 : List ℕ := [233911, 233917, 233921, 233923, 233939, 233941, 233969, 233983, 233993, 234007, 234029, 234043, 234067, 234083, 234089]

private theorem segment85_8_eq : primesIn 233903 234103 = segment85_8 := by decide +kernel

private def segment85_9 : List ℕ := [234103, 234121, 234131, 234139, 234149, 234161, 234167, 234181, 234187, 234191, 234193, 234197, 234203, 234211, 234217, 234239, 234259, 234271, 234281, 234287, 234293]

private theorem segment85_9_eq : primesIn 234103 234303 = segment85_9 := by decide +kernel

private def segment85_10 : List ℕ := [234317, 234319, 234323, 234331, 234341, 234343, 234361, 234383, 234431, 234457, 234461, 234463, 234467, 234473, 234499]

private theorem segment85_10_eq : primesIn 234303 234503 = segment85_10 := by decide +kernel

private def segment85_11 : List ℕ := [234511, 234527, 234529, 234539, 234541, 234547, 234571, 234587, 234589, 234599, 234613, 234629, 234653, 234659, 234673, 234683]

private theorem segment85_11_eq : primesIn 234503 234703 = segment85_11 := by decide +kernel

private def segment85_12 : List ℕ := [234713, 234721, 234727, 234733, 234743, 234749, 234769, 234781, 234791, 234799, 234803, 234809, 234811, 234833, 234847, 234851, 234863, 234869, 234893]

private theorem segment85_12_eq : primesIn 234703 234903 = segment85_12 := by decide +kernel

private def segment85_13 : List ℕ := [234907, 234917, 234931, 234947]

private theorem segment85_13_eq : primesIn 234903 234959 = segment85_13 := by decide +kernel

private def primes85_13 : List ℕ := segment85_13

private theorem primes85_13_eq : primesIn 234903 234959 = primes85_13 :=
  segment85_13_eq

private def primes85_12 : List ℕ := segment85_12 ++ primes85_13

private theorem primes85_12_eq : primesIn 234703 234959 = primes85_12 := by
  unfold primes85_12
  exact primesIn_join_checked (a := 234703) (b := 234903) (c := 234959)
    (xs := segment85_12) (ys := primes85_13) (by decide) (by decide)
    segment85_12_eq primes85_13_eq

private def primes85_11 : List ℕ := segment85_11 ++ primes85_12

private theorem primes85_11_eq : primesIn 234503 234959 = primes85_11 := by
  unfold primes85_11
  exact primesIn_join_checked (a := 234503) (b := 234703) (c := 234959)
    (xs := segment85_11) (ys := primes85_12) (by decide) (by decide)
    segment85_11_eq primes85_12_eq

private def primes85_10 : List ℕ := segment85_10 ++ primes85_11

private theorem primes85_10_eq : primesIn 234303 234959 = primes85_10 := by
  unfold primes85_10
  exact primesIn_join_checked (a := 234303) (b := 234503) (c := 234959)
    (xs := segment85_10) (ys := primes85_11) (by decide) (by decide)
    segment85_10_eq primes85_11_eq

private def primes85_9 : List ℕ := segment85_9 ++ primes85_10

private theorem primes85_9_eq : primesIn 234103 234959 = primes85_9 := by
  unfold primes85_9
  exact primesIn_join_checked (a := 234103) (b := 234303) (c := 234959)
    (xs := segment85_9) (ys := primes85_10) (by decide) (by decide)
    segment85_9_eq primes85_10_eq

private def primes85_8 : List ℕ := segment85_8 ++ primes85_9

private theorem primes85_8_eq : primesIn 233903 234959 = primes85_8 := by
  unfold primes85_8
  exact primesIn_join_checked (a := 233903) (b := 234103) (c := 234959)
    (xs := segment85_8) (ys := primes85_9) (by decide) (by decide)
    segment85_8_eq primes85_9_eq

private def primes85_7 : List ℕ := segment85_7 ++ primes85_8

private theorem primes85_7_eq : primesIn 233703 234959 = primes85_7 := by
  unfold primes85_7
  exact primesIn_join_checked (a := 233703) (b := 233903) (c := 234959)
    (xs := segment85_7) (ys := primes85_8) (by decide) (by decide)
    segment85_7_eq primes85_8_eq

private def primes85_6 : List ℕ := segment85_6 ++ primes85_7

private theorem primes85_6_eq : primesIn 233503 234959 = primes85_6 := by
  unfold primes85_6
  exact primesIn_join_checked (a := 233503) (b := 233703) (c := 234959)
    (xs := segment85_6) (ys := primes85_7) (by decide) (by decide)
    segment85_6_eq primes85_7_eq

private def primes85_5 : List ℕ := segment85_5 ++ primes85_6

private theorem primes85_5_eq : primesIn 233303 234959 = primes85_5 := by
  unfold primes85_5
  exact primesIn_join_checked (a := 233303) (b := 233503) (c := 234959)
    (xs := segment85_5) (ys := primes85_6) (by decide) (by decide)
    segment85_5_eq primes85_6_eq

private def primes85_4 : List ℕ := segment85_4 ++ primes85_5

private theorem primes85_4_eq : primesIn 233103 234959 = primes85_4 := by
  unfold primes85_4
  exact primesIn_join_checked (a := 233103) (b := 233303) (c := 234959)
    (xs := segment85_4) (ys := primes85_5) (by decide) (by decide)
    segment85_4_eq primes85_5_eq

private def primes85_3 : List ℕ := segment85_3 ++ primes85_4

private theorem primes85_3_eq : primesIn 232903 234959 = primes85_3 := by
  unfold primes85_3
  exact primesIn_join_checked (a := 232903) (b := 233103) (c := 234959)
    (xs := segment85_3) (ys := primes85_4) (by decide) (by decide)
    segment85_3_eq primes85_4_eq

private def primes85_2 : List ℕ := segment85_2 ++ primes85_3

private theorem primes85_2_eq : primesIn 232703 234959 = primes85_2 := by
  unfold primes85_2
  exact primesIn_join_checked (a := 232703) (b := 232903) (c := 234959)
    (xs := segment85_2) (ys := primes85_3) (by decide) (by decide)
    segment85_2_eq primes85_3_eq

private def primes85_1 : List ℕ := segment85_1 ++ primes85_2

private theorem primes85_1_eq : primesIn 232503 234959 = primes85_1 := by
  unfold primes85_1
  exact primesIn_join_checked (a := 232503) (b := 232703) (c := 234959)
    (xs := segment85_1) (ys := primes85_2) (by decide) (by decide)
    segment85_1_eq primes85_2_eq

private def primes85_0 : List ℕ := segment85_0 ++ primes85_1

private theorem primes85_0_eq : primesIn 232303 234959 = primes85_0 := by
  unfold primes85_0
  exact primesIn_join_checked (a := 232303) (b := 232503) (c := 234959)
    (xs := segment85_0) (ys := primes85_1) (by decide) (by decide)
    segment85_0_eq primes85_1_eq

private def lengths85 : List ℕ := [2, 1, 3, 2, 3, 2, 3, 1, 1, 2, 1, 2, 3, 1, 2, 2, 1, 3, 3, 1, 4, 5, 3, 1, 1, 2, 1, 1, 2, 1, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 3, 4, 1, 4, 1, 1, 1, 1, 3, 5, 1, 2, 4, 1, 2, 1, 1, 1, 2, 2, 4, 2, 1, 2, 1, 1, 1, 1, 2, 1, 4, 2, 8, 1, 1, 4, 6, 1, 1, 1, 5, 1, 1, 5, 1, 3, 1, 1, 2, 2, 6, 1, 6, 1, 2, 2, 1, 2, 1, 1]

theorem clusterBlock85 :
    VerifiedClusterBlock ⟨8300, 232303, some 232259⟩ ⟨8400, 234959, some 234947⟩ := by
  refine ⟨primes85_0, lengths85, primes85_0_eq, ?_, by decide +kernel⟩
  exact (encodedLengths_eq 8300 100 (by decide) (by decide +kernel)).trans (by decide +kernel)

private def segment86_0 : List ℕ := [234959, 234961, 234967, 234977, 234979, 234989, 235003, 235007, 235009, 235013, 235043, 235051, 235057, 235069, 235091, 235099, 235111, 235117]

private theorem segment86_0_eq : primesIn 234959 235159 = segment86_0 := by decide +kernel

private def segment86_1 : List ℕ := [235159, 235171, 235177, 235181, 235199, 235211, 235231, 235241, 235243, 235273, 235289, 235307, 235309, 235337, 235349]

private theorem segment86_1_eq : primesIn 235159 235359 = segment86_1 := by decide +kernel

private def segment86_2 : List ℕ := [235369, 235397, 235439, 235441, 235447, 235483, 235489, 235493, 235513, 235519, 235523, 235537, 235541, 235553]

private theorem segment86_2_eq : primesIn 235359 235559 = segment86_2 := by decide +kernel

private def segment86_3 : List ℕ := [235559, 235577, 235591, 235601, 235607, 235621, 235661, 235663, 235673, 235679, 235699, 235723, 235747, 235751]

private theorem segment86_3_eq : primesIn 235559 235759 = segment86_3 := by decide +kernel

private def segment86_4 : List ℕ := [235783, 235787, 235789, 235793, 235811, 235813, 235849, 235871, 235877, 235889, 235891, 235901, 235919, 235927, 235951]

private theorem segment86_4_eq : primesIn 235759 235959 = segment86_4 := by decide +kernel

private def segment86_5 : List ℕ := [235967, 235979, 235997, 236017, 236021, 236053, 236063, 236069, 236077, 236087, 236107, 236111, 236129, 236143, 236153]

private theorem segment86_5_eq : primesIn 235959 236159 = segment86_5 := by decide +kernel

private def segment86_6 : List ℕ := [236167, 236207, 236209, 236219, 236231, 236261, 236287, 236293, 236297, 236323, 236329, 236333, 236339]

private theorem segment86_6_eq : primesIn 236159 236359 = segment86_6 := by decide +kernel

private def segment86_7 : List ℕ := [236377, 236381, 236387, 236399, 236407, 236429, 236449, 236461, 236471, 236477, 236479, 236503, 236507, 236519, 236527, 236549]

private theorem segment86_7_eq : primesIn 236359 236559 = segment86_7 := by decide +kernel

private def segment86_8 : List ℕ := [236563, 236573, 236609, 236627, 236641, 236653, 236659, 236681, 236699, 236701, 236707, 236713, 236723, 236729, 236737, 236749]

private theorem segment86_8_eq : primesIn 236559 236759 = segment86_8 := by decide +kernel

private def segment86_9 : List ℕ := [236771, 236773, 236779, 236783, 236807, 236813, 236867, 236869, 236879, 236881, 236891, 236893, 236897, 236909, 236917, 236947]

private theorem segment86_9_eq : primesIn 236759 236959 = segment86_9 := by decide +kernel

private def segment86_10 : List ℕ := [236981, 236983, 236993, 237011, 237019, 237043, 237053, 237067, 237071, 237073, 237089, 237091, 237137, 237143, 237151, 237157]

private theorem segment86_10_eq : primesIn 236959 237159 = segment86_10 := by decide +kernel

private def segment86_11 : List ℕ := [237161, 237163, 237173, 237179, 237203, 237217, 237233, 237257, 237271, 237277, 237283, 237287, 237301, 237313, 237319, 237331, 237343]

private theorem segment86_11_eq : primesIn 237159 237359 = segment86_11 := by decide +kernel

private def segment86_12 : List ℕ := [237361, 237373, 237379, 237401, 237409, 237467, 237487, 237509, 237547]

private theorem segment86_12_eq : primesIn 237359 237559 = segment86_12 := by decide +kernel

private def segment86_13 : List ℕ := [237563, 237571, 237581, 237607, 237619, 237631, 237673, 237683, 237689, 237691, 237701, 237707, 237733, 237737]

private theorem segment86_13_eq : primesIn 237559 237749 = segment86_13 := by decide +kernel

private def primes86_13 : List ℕ := segment86_13

private theorem primes86_13_eq : primesIn 237559 237749 = primes86_13 :=
  segment86_13_eq

private def primes86_12 : List ℕ := segment86_12 ++ primes86_13

private theorem primes86_12_eq : primesIn 237359 237749 = primes86_12 := by
  unfold primes86_12
  exact primesIn_join_checked (a := 237359) (b := 237559) (c := 237749)
    (xs := segment86_12) (ys := primes86_13) (by decide) (by decide)
    segment86_12_eq primes86_13_eq

private def primes86_11 : List ℕ := segment86_11 ++ primes86_12

private theorem primes86_11_eq : primesIn 237159 237749 = primes86_11 := by
  unfold primes86_11
  exact primesIn_join_checked (a := 237159) (b := 237359) (c := 237749)
    (xs := segment86_11) (ys := primes86_12) (by decide) (by decide)
    segment86_11_eq primes86_12_eq

private def primes86_10 : List ℕ := segment86_10 ++ primes86_11

private theorem primes86_10_eq : primesIn 236959 237749 = primes86_10 := by
  unfold primes86_10
  exact primesIn_join_checked (a := 236959) (b := 237159) (c := 237749)
    (xs := segment86_10) (ys := primes86_11) (by decide) (by decide)
    segment86_10_eq primes86_11_eq

private def primes86_9 : List ℕ := segment86_9 ++ primes86_10

private theorem primes86_9_eq : primesIn 236759 237749 = primes86_9 := by
  unfold primes86_9
  exact primesIn_join_checked (a := 236759) (b := 236959) (c := 237749)
    (xs := segment86_9) (ys := primes86_10) (by decide) (by decide)
    segment86_9_eq primes86_10_eq

private def primes86_8 : List ℕ := segment86_8 ++ primes86_9

private theorem primes86_8_eq : primesIn 236559 237749 = primes86_8 := by
  unfold primes86_8
  exact primesIn_join_checked (a := 236559) (b := 236759) (c := 237749)
    (xs := segment86_8) (ys := primes86_9) (by decide) (by decide)
    segment86_8_eq primes86_9_eq

private def primes86_7 : List ℕ := segment86_7 ++ primes86_8

private theorem primes86_7_eq : primesIn 236359 237749 = primes86_7 := by
  unfold primes86_7
  exact primesIn_join_checked (a := 236359) (b := 236559) (c := 237749)
    (xs := segment86_7) (ys := primes86_8) (by decide) (by decide)
    segment86_7_eq primes86_8_eq

private def primes86_6 : List ℕ := segment86_6 ++ primes86_7

private theorem primes86_6_eq : primesIn 236159 237749 = primes86_6 := by
  unfold primes86_6
  exact primesIn_join_checked (a := 236159) (b := 236359) (c := 237749)
    (xs := segment86_6) (ys := primes86_7) (by decide) (by decide)
    segment86_6_eq primes86_7_eq

private def primes86_5 : List ℕ := segment86_5 ++ primes86_6

private theorem primes86_5_eq : primesIn 235959 237749 = primes86_5 := by
  unfold primes86_5
  exact primesIn_join_checked (a := 235959) (b := 236159) (c := 237749)
    (xs := segment86_5) (ys := primes86_6) (by decide) (by decide)
    segment86_5_eq primes86_6_eq

private def primes86_4 : List ℕ := segment86_4 ++ primes86_5

private theorem primes86_4_eq : primesIn 235759 237749 = primes86_4 := by
  unfold primes86_4
  exact primesIn_join_checked (a := 235759) (b := 235959) (c := 237749)
    (xs := segment86_4) (ys := primes86_5) (by decide) (by decide)
    segment86_4_eq primes86_5_eq

private def primes86_3 : List ℕ := segment86_3 ++ primes86_4

private theorem primes86_3_eq : primesIn 235559 237749 = primes86_3 := by
  unfold primes86_3
  exact primesIn_join_checked (a := 235559) (b := 235759) (c := 237749)
    (xs := segment86_3) (ys := primes86_4) (by decide) (by decide)
    segment86_3_eq primes86_4_eq

private def primes86_2 : List ℕ := segment86_2 ++ primes86_3

private theorem primes86_2_eq : primesIn 235359 237749 = primes86_2 := by
  unfold primes86_2
  exact primesIn_join_checked (a := 235359) (b := 235559) (c := 237749)
    (xs := segment86_2) (ys := primes86_3) (by decide) (by decide)
    segment86_2_eq primes86_3_eq

private def primes86_1 : List ℕ := segment86_1 ++ primes86_2

private theorem primes86_1_eq : primesIn 235159 237749 = primes86_1 := by
  unfold primes86_1
  exact primesIn_join_checked (a := 235159) (b := 235359) (c := 237749)
    (xs := segment86_1) (ys := primes86_2) (by decide) (by decide)
    segment86_1_eq primes86_2_eq

private def primes86_0 : List ℕ := segment86_0 ++ primes86_1

private theorem primes86_0_eq : primesIn 234959 237749 = primes86_0 := by
  unfold primes86_0
  exact primesIn_join_checked (a := 234959) (b := 235159) (c := 237749)
    (xs := segment86_0) (ys := primes86_1) (by decide) (by decide)
    segment86_0_eq primes86_1_eq

private def lengths86 : List ℕ := [6, 4, 3, 1, 2, 2, 1, 3, 1, 1, 3, 1, 1, 2, 1, 1, 1, 1, 3, 3, 3, 2, 2, 1, 3, 1, 4, 1, 1, 2, 4, 2, 1, 2, 3, 2, 1, 1, 1, 1, 2, 5, 2, 1, 2, 1, 3, 1, 1, 3, 4, 3, 2, 1, 1, 4, 2, 2, 1, 2, 1, 1, 1, 2, 1, 7, 1, 4, 2, 7, 2, 1, 3, 2, 2, 3, 2, 8, 1, 1, 1, 1, 4, 1, 2, 1, 1, 1, 2, 2, 1, 1, 1, 1, 3, 1, 1, 1, 6, 2]

theorem clusterBlock86 :
    VerifiedClusterBlock ⟨8400, 234959, some 234947⟩ ⟨8500, 237749, some 237737⟩ := by
  refine ⟨primes86_0, lengths86, primes86_0_eq, ?_, by decide +kernel⟩
  exact (encodedLengths_eq 8400 100 (by decide) (by decide +kernel)).trans (by decide +kernel)

private def segment87_0 : List ℕ := [237749, 237763, 237767, 237781, 237791, 237821, 237851, 237857, 237859, 237877, 237883, 237901, 237911, 237929]

private theorem segment87_0_eq : primesIn 237749 237949 = segment87_0 := by decide +kernel

private def segment87_1 : List ℕ := [237959, 237967, 237971, 237973, 237977, 237997, 238001, 238009, 238019, 238031, 238037, 238039, 238079, 238081, 238093, 238099, 238103, 238109, 238141]

private theorem segment87_1_eq : primesIn 237949 238149 = segment87_1 := by decide +kernel

private def segment87_2 : List ℕ := [238151, 238157, 238159, 238163, 238171, 238181, 238201, 238207, 238213, 238223, 238229, 238237, 238247, 238261, 238267, 238291, 238307, 238313, 238321, 238331, 238339]

private theorem segment87_2_eq : primesIn 238149 238349 = segment87_2 := by decide +kernel

private def segment87_3 : List ℕ := [238361, 238363, 238369, 238373, 238397, 238417, 238423, 238439, 238451, 238463, 238471, 238477, 238481, 238499, 238519, 238529, 238531, 238547]

private theorem segment87_3_eq : primesIn 238349 238549 = segment87_3 := by decide +kernel

private def segment87_4 : List ℕ := [238573, 238591, 238627, 238639, 238649, 238657, 238673, 238681, 238691, 238703, 238709, 238723, 238727, 238729, 238747]

private theorem segment87_4_eq : primesIn 238549 238749 = segment87_4 := by decide +kernel

private def segment87_5 : List ℕ := [238759, 238781, 238789, 238801, 238829, 238837, 238841, 238853, 238859, 238877, 238879, 238883, 238897, 238919, 238921, 238939, 238943]

private theorem segment87_5_eq : primesIn 238749 238949 = segment87_5 := by decide +kernel

private def segment87_6 : List ℕ := [238949, 238967, 238991, 239017, 239023, 239027, 239053, 239069, 239081, 239087, 239119, 239137, 239147]

private theorem segment87_6_eq : primesIn 238949 239149 = segment87_6 := by decide +kernel

private def segment87_7 : List ℕ := [239167, 239171, 239179, 239201, 239231, 239233, 239237, 239243, 239251, 239263, 239273, 239287, 239297, 239329, 239333, 239347]

private theorem segment87_7_eq : primesIn 239149 239349 = segment87_7 := by decide +kernel

private def segment87_8 : List ℕ := [239357, 239383, 239387, 239389, 239417, 239423, 239429, 239431, 239441, 239461, 239489, 239509, 239521, 239527, 239531, 239539, 239543]

private theorem segment87_8_eq : primesIn 239349 239549 = segment87_8 := by decide +kernel

private def segment87_9 : List ℕ := [239557, 239567, 239579, 239587, 239597, 239611, 239623, 239633, 239641, 239671, 239689, 239699, 239711, 239713, 239731, 239737]

private theorem segment87_9_eq : primesIn 239549 239749 = segment87_9 := by decide +kernel

private def segment87_10 : List ℕ := [239753, 239779, 239783, 239803, 239807, 239831, 239843, 239849, 239851, 239857, 239873, 239879, 239893, 239929, 239933, 239947]

private theorem segment87_10_eq : primesIn 239749 239949 = segment87_10 := by decide +kernel

private def segment87_11 : List ℕ := [239957, 239963, 239977, 239999, 240007, 240011, 240017, 240041, 240043, 240047, 240049, 240059, 240073, 240089, 240101, 240109, 240113, 240131, 240139]

private theorem segment87_11_eq : primesIn 239949 240149 = segment87_11 := by decide +kernel

private def segment87_12 : List ℕ := [240151, 240169, 240173, 240197, 240203, 240209, 240257, 240259, 240263, 240271, 240283, 240287, 240319, 240341, 240347]

private theorem segment87_12_eq : primesIn 240149 240349 = segment87_12 := by decide +kernel

private def segment87_13 : List ℕ := [240349, 240353, 240371, 240379, 240421, 240433, 240437, 240473, 240479]

private theorem segment87_13_eq : primesIn 240349 240491 = segment87_13 := by decide +kernel

private def primes87_13 : List ℕ := segment87_13

private theorem primes87_13_eq : primesIn 240349 240491 = primes87_13 :=
  segment87_13_eq

private def primes87_12 : List ℕ := segment87_12 ++ primes87_13

private theorem primes87_12_eq : primesIn 240149 240491 = primes87_12 := by
  unfold primes87_12
  exact primesIn_join_checked (a := 240149) (b := 240349) (c := 240491)
    (xs := segment87_12) (ys := primes87_13) (by decide) (by decide)
    segment87_12_eq primes87_13_eq

private def primes87_11 : List ℕ := segment87_11 ++ primes87_12

private theorem primes87_11_eq : primesIn 239949 240491 = primes87_11 := by
  unfold primes87_11
  exact primesIn_join_checked (a := 239949) (b := 240149) (c := 240491)
    (xs := segment87_11) (ys := primes87_12) (by decide) (by decide)
    segment87_11_eq primes87_12_eq

private def primes87_10 : List ℕ := segment87_10 ++ primes87_11

private theorem primes87_10_eq : primesIn 239749 240491 = primes87_10 := by
  unfold primes87_10
  exact primesIn_join_checked (a := 239749) (b := 239949) (c := 240491)
    (xs := segment87_10) (ys := primes87_11) (by decide) (by decide)
    segment87_10_eq primes87_11_eq

private def primes87_9 : List ℕ := segment87_9 ++ primes87_10

private theorem primes87_9_eq : primesIn 239549 240491 = primes87_9 := by
  unfold primes87_9
  exact primesIn_join_checked (a := 239549) (b := 239749) (c := 240491)
    (xs := segment87_9) (ys := primes87_10) (by decide) (by decide)
    segment87_9_eq primes87_10_eq

private def primes87_8 : List ℕ := segment87_8 ++ primes87_9

private theorem primes87_8_eq : primesIn 239349 240491 = primes87_8 := by
  unfold primes87_8
  exact primesIn_join_checked (a := 239349) (b := 239549) (c := 240491)
    (xs := segment87_8) (ys := primes87_9) (by decide) (by decide)
    segment87_8_eq primes87_9_eq

private def primes87_7 : List ℕ := segment87_7 ++ primes87_8

private theorem primes87_7_eq : primesIn 239149 240491 = primes87_7 := by
  unfold primes87_7
  exact primesIn_join_checked (a := 239149) (b := 239349) (c := 240491)
    (xs := segment87_7) (ys := primes87_8) (by decide) (by decide)
    segment87_7_eq primes87_8_eq

private def primes87_6 : List ℕ := segment87_6 ++ primes87_7

private theorem primes87_6_eq : primesIn 238949 240491 = primes87_6 := by
  unfold primes87_6
  exact primesIn_join_checked (a := 238949) (b := 239149) (c := 240491)
    (xs := segment87_6) (ys := primes87_7) (by decide) (by decide)
    segment87_6_eq primes87_7_eq

private def primes87_5 : List ℕ := segment87_5 ++ primes87_6

private theorem primes87_5_eq : primesIn 238749 240491 = primes87_5 := by
  unfold primes87_5
  exact primesIn_join_checked (a := 238749) (b := 238949) (c := 240491)
    (xs := segment87_5) (ys := primes87_6) (by decide) (by decide)
    segment87_5_eq primes87_6_eq

private def primes87_4 : List ℕ := segment87_4 ++ primes87_5

private theorem primes87_4_eq : primesIn 238549 240491 = primes87_4 := by
  unfold primes87_4
  exact primesIn_join_checked (a := 238549) (b := 238749) (c := 240491)
    (xs := segment87_4) (ys := primes87_5) (by decide) (by decide)
    segment87_4_eq primes87_5_eq

private def primes87_3 : List ℕ := segment87_3 ++ primes87_4

private theorem primes87_3_eq : primesIn 238349 240491 = primes87_3 := by
  unfold primes87_3
  exact primesIn_join_checked (a := 238349) (b := 238549) (c := 240491)
    (xs := segment87_3) (ys := primes87_4) (by decide) (by decide)
    segment87_3_eq primes87_4_eq

private def primes87_2 : List ℕ := segment87_2 ++ primes87_3

private theorem primes87_2_eq : primesIn 238149 240491 = primes87_2 := by
  unfold primes87_2
  exact primesIn_join_checked (a := 238149) (b := 238349) (c := 240491)
    (xs := segment87_2) (ys := primes87_3) (by decide) (by decide)
    segment87_2_eq primes87_3_eq

private def primes87_1 : List ℕ := segment87_1 ++ primes87_2

private theorem primes87_1_eq : primesIn 237949 240491 = primes87_1 := by
  unfold primes87_1
  exact primesIn_join_checked (a := 237949) (b := 238149) (c := 240491)
    (xs := segment87_1) (ys := primes87_2) (by decide) (by decide)
    segment87_1_eq primes87_2_eq

private def primes87_0 : List ℕ := segment87_0 ++ primes87_1

private theorem primes87_0_eq : primesIn 237749 240491 = primes87_0 := by
  unfold primes87_0
  exact primesIn_join_checked (a := 237749) (b := 237949) (c := 240491)
    (xs := segment87_0) (ys := primes87_1) (by decide) (by decide)
    segment87_0_eq primes87_1_eq

private def lengths87 : List ℕ := [1, 2, 2, 1, 3, 2, 2, 1, 5, 4, 3, 2, 4, 7, 7, 2, 1, 5, 4, 1, 2, 1, 1, 4, 1, 3, 1, 1, 1, 1, 3, 3, 2, 3, 1, 1, 2, 1, 3, 2, 3, 1, 2, 3, 1, 1, 3, 1, 1, 2, 1, 2, 3, 1, 5, 2, 2, 2, 2, 3, 5, 1, 1, 1, 5, 2, 3, 1, 3, 1, 2, 2, 2, 1, 2, 2, 1, 4, 2, 1, 2, 3, 1, 4, 5, 1, 1, 3, 2, 1, 2, 3, 4, 2, 1, 4, 2, 1, 2, 2]

theorem clusterBlock87 :
    VerifiedClusterBlock ⟨8500, 237749, some 237737⟩ ⟨8600, 240491, some 240479⟩ := by
  refine ⟨primes87_0, lengths87, primes87_0_eq, ?_, by decide +kernel⟩
  exact (encodedLengths_eq 8500 100 (by decide) (by decide +kernel)).trans (by decide +kernel)

private def segment88_0 : List ℕ := [240491, 240503, 240509, 240517, 240551, 240571, 240587, 240589, 240599, 240607, 240623, 240631, 240641, 240659, 240677]

private theorem segment88_0_eq : primesIn 240491 240691 = segment88_0 := by decide +kernel

private def segment88_1 : List ℕ := [240701, 240707, 240719, 240727, 240733, 240739, 240743, 240763, 240769, 240797, 240811, 240829, 240841, 240853, 240859, 240869, 240881, 240883]

private theorem segment88_1_eq : primesIn 240691 240891 = segment88_1 := by decide +kernel

private def segment88_2 : List ℕ := [240893, 240899, 240913, 240943, 240953, 240959, 240967, 240997, 241013, 241027, 241037, 241049, 241051, 241061, 241067, 241069, 241079]

private theorem segment88_2_eq : primesIn 240891 241091 = segment88_2 := by decide +kernel

private def segment88_3 : List ℕ := [241093, 241117, 241127, 241141, 241169, 241177, 241183, 241207, 241229, 241249, 241253, 241259, 241261, 241271]

private theorem segment88_3_eq : primesIn 241091 241291 = segment88_3 := by decide +kernel

private def segment88_4 : List ℕ := [241291, 241303, 241313, 241321, 241327, 241333, 241337, 241343, 241361, 241363, 241391, 241393, 241421, 241429, 241441, 241453, 241463, 241469, 241489]

private theorem segment88_4_eq : primesIn 241291 241491 = segment88_4 := by decide +kernel

private def segment88_5 : List ℕ := [241511, 241513, 241517, 241537, 241543, 241559, 241561, 241567, 241589, 241597, 241601, 241603, 241639, 241643, 241651, 241663, 241667, 241679, 241687]

private theorem segment88_5_eq : primesIn 241491 241691 = segment88_5 := by decide +kernel

private def segment88_6 : List ℕ := [241691, 241711, 241727, 241739, 241771, 241781, 241783, 241793, 241807, 241811, 241817, 241823, 241847, 241861, 241867, 241873, 241877, 241883]

private theorem segment88_6_eq : primesIn 241691 241891 = segment88_6 := by decide +kernel

private def segment88_7 : List ℕ := [241903, 241907, 241919, 241921, 241931, 241939, 241951, 241963, 241973, 241979, 241981, 241993, 242009, 242057, 242059, 242069, 242083]

private theorem segment88_7_eq : primesIn 241891 242091 = segment88_7 := by decide +kernel

private def segment88_8 : List ℕ := [242093, 242101, 242119, 242129, 242147, 242161, 242171, 242173, 242197, 242201, 242227, 242243, 242257, 242261, 242273, 242279]

private theorem segment88_8_eq : primesIn 242091 242291 = segment88_8 := by decide +kernel

private def segment88_9 : List ℕ := [242309, 242329, 242357, 242371, 242377, 242393, 242399, 242413, 242419, 242441, 242447, 242449, 242453, 242467, 242479, 242483]

private theorem segment88_9_eq : primesIn 242291 242491 = segment88_9 := by decide +kernel

private def segment88_10 : List ℕ := [242491, 242509, 242519, 242521, 242533, 242551, 242591, 242603, 242617, 242621, 242629, 242633, 242639, 242647, 242659, 242677, 242681, 242689]

private theorem segment88_10_eq : primesIn 242491 242691 = segment88_10 := by decide +kernel

private def segment88_11 : List ℕ := [242713, 242729, 242731, 242747, 242773, 242779, 242789, 242797, 242807, 242813, 242819, 242863, 242867, 242873, 242887]

private theorem segment88_11_eq : primesIn 242691 242891 = segment88_11 := by decide +kernel

private def segment88_12 : List ℕ := [242911, 242923, 242927, 242971, 242989, 242999, 243011, 243031, 243073, 243077]

private theorem segment88_12_eq : primesIn 242891 243091 = segment88_12 := by decide +kernel

private def segment88_13 : List ℕ := [243091, 243101, 243109, 243119, 243121, 243137]

private theorem segment88_13_eq : primesIn 243091 243149 = segment88_13 := by decide +kernel

private def primes88_13 : List ℕ := segment88_13

private theorem primes88_13_eq : primesIn 243091 243149 = primes88_13 :=
  segment88_13_eq

private def primes88_12 : List ℕ := segment88_12 ++ primes88_13

private theorem primes88_12_eq : primesIn 242891 243149 = primes88_12 := by
  unfold primes88_12
  exact primesIn_join_checked (a := 242891) (b := 243091) (c := 243149)
    (xs := segment88_12) (ys := primes88_13) (by decide) (by decide)
    segment88_12_eq primes88_13_eq

private def primes88_11 : List ℕ := segment88_11 ++ primes88_12

private theorem primes88_11_eq : primesIn 242691 243149 = primes88_11 := by
  unfold primes88_11
  exact primesIn_join_checked (a := 242691) (b := 242891) (c := 243149)
    (xs := segment88_11) (ys := primes88_12) (by decide) (by decide)
    segment88_11_eq primes88_12_eq

private def primes88_10 : List ℕ := segment88_10 ++ primes88_11

private theorem primes88_10_eq : primesIn 242491 243149 = primes88_10 := by
  unfold primes88_10
  exact primesIn_join_checked (a := 242491) (b := 242691) (c := 243149)
    (xs := segment88_10) (ys := primes88_11) (by decide) (by decide)
    segment88_10_eq primes88_11_eq

private def primes88_9 : List ℕ := segment88_9 ++ primes88_10

private theorem primes88_9_eq : primesIn 242291 243149 = primes88_9 := by
  unfold primes88_9
  exact primesIn_join_checked (a := 242291) (b := 242491) (c := 243149)
    (xs := segment88_9) (ys := primes88_10) (by decide) (by decide)
    segment88_9_eq primes88_10_eq

private def primes88_8 : List ℕ := segment88_8 ++ primes88_9

private theorem primes88_8_eq : primesIn 242091 243149 = primes88_8 := by
  unfold primes88_8
  exact primesIn_join_checked (a := 242091) (b := 242291) (c := 243149)
    (xs := segment88_8) (ys := primes88_9) (by decide) (by decide)
    segment88_8_eq primes88_9_eq

private def primes88_7 : List ℕ := segment88_7 ++ primes88_8

private theorem primes88_7_eq : primesIn 241891 243149 = primes88_7 := by
  unfold primes88_7
  exact primesIn_join_checked (a := 241891) (b := 242091) (c := 243149)
    (xs := segment88_7) (ys := primes88_8) (by decide) (by decide)
    segment88_7_eq primes88_8_eq

private def primes88_6 : List ℕ := segment88_6 ++ primes88_7

private theorem primes88_6_eq : primesIn 241691 243149 = primes88_6 := by
  unfold primes88_6
  exact primesIn_join_checked (a := 241691) (b := 241891) (c := 243149)
    (xs := segment88_6) (ys := primes88_7) (by decide) (by decide)
    segment88_6_eq primes88_7_eq

private def primes88_5 : List ℕ := segment88_5 ++ primes88_6

private theorem primes88_5_eq : primesIn 241491 243149 = primes88_5 := by
  unfold primes88_5
  exact primesIn_join_checked (a := 241491) (b := 241691) (c := 243149)
    (xs := segment88_5) (ys := primes88_6) (by decide) (by decide)
    segment88_5_eq primes88_6_eq

private def primes88_4 : List ℕ := segment88_4 ++ primes88_5

private theorem primes88_4_eq : primesIn 241291 243149 = primes88_4 := by
  unfold primes88_4
  exact primesIn_join_checked (a := 241291) (b := 241491) (c := 243149)
    (xs := segment88_4) (ys := primes88_5) (by decide) (by decide)
    segment88_4_eq primes88_5_eq

private def primes88_3 : List ℕ := segment88_3 ++ primes88_4

private theorem primes88_3_eq : primesIn 241091 243149 = primes88_3 := by
  unfold primes88_3
  exact primesIn_join_checked (a := 241091) (b := 241291) (c := 243149)
    (xs := segment88_3) (ys := primes88_4) (by decide) (by decide)
    segment88_3_eq primes88_4_eq

private def primes88_2 : List ℕ := segment88_2 ++ primes88_3

private theorem primes88_2_eq : primesIn 240891 243149 = primes88_2 := by
  unfold primes88_2
  exact primesIn_join_checked (a := 240891) (b := 241091) (c := 243149)
    (xs := segment88_2) (ys := primes88_3) (by decide) (by decide)
    segment88_2_eq primes88_3_eq

private def primes88_1 : List ℕ := segment88_1 ++ primes88_2

private theorem primes88_1_eq : primesIn 240691 243149 = primes88_1 := by
  unfold primes88_1
  exact primesIn_join_checked (a := 240691) (b := 240891) (c := 243149)
    (xs := segment88_1) (ys := primes88_2) (by decide) (by decide)
    segment88_1_eq primes88_2_eq

private def primes88_0 : List ℕ := segment88_0 ++ primes88_1

private theorem primes88_0_eq : primesIn 240491 243149 = primes88_0 := by
  unfold primes88_0
  exact primesIn_join_checked (a := 240491) (b := 240691) (c := 243149)
    (xs := segment88_0) (ys := primes88_1) (by decide) (by decide)
    segment88_0_eq primes88_1_eq

private def lengths88 : List ℕ := [1, 3, 1, 1, 4, 3, 1, 1, 2, 5, 2, 1, 1, 1, 1, 3, 4, 1, 4, 1, 1, 2, 6, 1, 2, 1, 3, 1, 1, 5, 1, 7, 2, 2, 2, 1, 3, 1, 3, 2, 3, 4, 3, 2, 3, 1, 1, 1, 4, 4, 1, 5, 2, 4, 1, 4, 1, 1, 3, 3, 2, 1, 3, 2, 1, 1, 2, 2, 1, 1, 1, 2, 2, 2, 4, 1, 3, 3, 1, 1, 1, 1, 6, 1, 3, 1, 2, 1, 7, 3, 1, 1, 2, 1, 2, 1, 1, 2, 5, 1]

theorem clusterBlock88 :
    VerifiedClusterBlock ⟨8600, 240491, some 240479⟩ ⟨8700, 243149, some 243137⟩ := by
  refine ⟨primes88_0, lengths88, primes88_0_eq, ?_, by decide +kernel⟩
  exact (encodedLengths_eq 8600 100 (by decide) (by decide +kernel)).trans (by decide +kernel)

private def segment89_0 : List ℕ := [243149, 243157, 243161, 243167, 243197, 243203, 243209, 243227, 243233, 243239, 243259, 243263, 243301, 243311, 243343]

private theorem segment89_0_eq : primesIn 243149 243349 = segment89_0 := by decide +kernel

private def segment89_1 : List ℕ := [243367, 243391, 243401, 243403, 243421, 243431, 243433, 243437, 243461, 243469, 243473, 243479, 243487, 243517, 243521, 243527, 243533, 243539]

private theorem segment89_1_eq : primesIn 243349 243549 = segment89_1 := by decide +kernel

private def segment89_2 : List ℕ := [243553, 243577, 243583, 243587, 243589, 243613, 243623, 243631, 243643, 243647, 243671, 243673, 243701, 243703, 243707, 243709]

private theorem segment89_2_eq : primesIn 243549 243749 = segment89_2 := by decide +kernel

private def segment89_3 : List ℕ := [243769, 243781, 243787, 243799, 243809, 243829, 243839, 243851, 243857, 243863, 243871, 243889, 243911, 243917, 243931]

private theorem segment89_3_eq : primesIn 243749 243949 = segment89_3 := by decide +kernel

private def segment89_4 : List ℕ := [243953, 243973, 243989, 244003, 244009, 244021, 244033, 244043, 244087, 244091, 244109, 244121, 244129, 244141, 244147]

private theorem segment89_4_eq : primesIn 243949 244149 = segment89_4 := by decide +kernel

private def segment89_5 : List ℕ := [244157, 244159, 244177, 244199, 244217, 244219, 244243, 244247, 244253, 244261, 244291, 244297, 244301, 244303, 244313, 244333, 244339]

private theorem segment89_5_eq : primesIn 244149 244349 = segment89_5 := by decide +kernel

private def segment89_6 : List ℕ := [244351, 244357, 244367, 244379, 244381, 244393, 244399, 244403, 244411, 244423, 244429, 244451, 244457, 244463, 244471, 244481, 244493, 244507, 244529, 244547]

private theorem segment89_6_eq : primesIn 244349 244549 = segment89_6 := by decide +kernel

private def segment89_7 : List ℕ := [244553, 244561, 244567, 244583, 244589, 244597, 244603, 244619, 244633, 244637, 244639, 244667, 244669, 244687, 244691, 244703, 244711, 244721, 244733, 244747]

private theorem segment89_7_eq : primesIn 244549 244749 = segment89_7 := by decide +kernel

private def segment89_8 : List ℕ := [244753, 244759, 244781, 244787, 244813, 244837, 244841, 244843, 244859, 244861, 244873, 244877, 244889, 244897, 244901, 244939, 244943]

private theorem segment89_8_eq : primesIn 244749 244949 = segment89_8 := by decide +kernel

private def segment89_9 : List ℕ := [244957, 244997, 245023, 245029, 245033, 245039, 245071, 245083, 245087, 245107, 245129, 245131]

private theorem segment89_9_eq : primesIn 244949 245149 = segment89_9 := by decide +kernel

private def segment89_10 : List ℕ := [245149, 245171, 245173, 245177, 245183, 245209, 245251, 245257, 245261, 245269, 245279, 245291, 245299, 245317, 245321, 245339]

private theorem segment89_10_eq : primesIn 245149 245349 = segment89_10 := by decide +kernel

private def segment89_11 : List ℕ := [245383, 245389, 245407, 245411, 245417, 245419, 245437, 245471, 245473, 245477, 245501, 245513, 245519, 245521, 245527, 245533]

private theorem segment89_11_eq : primesIn 245349 245549 = segment89_11 := by decide +kernel

private def segment89_12 : List ℕ := [245561, 245563, 245587, 245591, 245593, 245621, 245627, 245629, 245639, 245653, 245671, 245681, 245683, 245711, 245719, 245723, 245741, 245747]

private theorem segment89_12_eq : primesIn 245549 245749 = segment89_12 := by decide +kernel

private def segment89_13 : List ℕ := [245753, 245759, 245771, 245783, 245789, 245821, 245849, 245851, 245863, 245881, 245897, 245899, 245909, 245911, 245941]

private theorem segment89_13_eq : primesIn 245749 245949 = segment89_13 := by decide +kernel

private def segment89_14 : List ℕ := []

private theorem segment89_14_eq : primesIn 245949 245963 = segment89_14 := by decide +kernel

private def primes89_14 : List ℕ := segment89_14

private theorem primes89_14_eq : primesIn 245949 245963 = primes89_14 :=
  segment89_14_eq

private def primes89_13 : List ℕ := segment89_13 ++ primes89_14

private theorem primes89_13_eq : primesIn 245749 245963 = primes89_13 := by
  unfold primes89_13
  exact primesIn_join_checked (a := 245749) (b := 245949) (c := 245963)
    (xs := segment89_13) (ys := primes89_14) (by decide) (by decide)
    segment89_13_eq primes89_14_eq

private def primes89_12 : List ℕ := segment89_12 ++ primes89_13

private theorem primes89_12_eq : primesIn 245549 245963 = primes89_12 := by
  unfold primes89_12
  exact primesIn_join_checked (a := 245549) (b := 245749) (c := 245963)
    (xs := segment89_12) (ys := primes89_13) (by decide) (by decide)
    segment89_12_eq primes89_13_eq

private def primes89_11 : List ℕ := segment89_11 ++ primes89_12

private theorem primes89_11_eq : primesIn 245349 245963 = primes89_11 := by
  unfold primes89_11
  exact primesIn_join_checked (a := 245349) (b := 245549) (c := 245963)
    (xs := segment89_11) (ys := primes89_12) (by decide) (by decide)
    segment89_11_eq primes89_12_eq

private def primes89_10 : List ℕ := segment89_10 ++ primes89_11

private theorem primes89_10_eq : primesIn 245149 245963 = primes89_10 := by
  unfold primes89_10
  exact primesIn_join_checked (a := 245149) (b := 245349) (c := 245963)
    (xs := segment89_10) (ys := primes89_11) (by decide) (by decide)
    segment89_10_eq primes89_11_eq

private def primes89_9 : List ℕ := segment89_9 ++ primes89_10

private theorem primes89_9_eq : primesIn 244949 245963 = primes89_9 := by
  unfold primes89_9
  exact primesIn_join_checked (a := 244949) (b := 245149) (c := 245963)
    (xs := segment89_9) (ys := primes89_10) (by decide) (by decide)
    segment89_9_eq primes89_10_eq

private def primes89_8 : List ℕ := segment89_8 ++ primes89_9

private theorem primes89_8_eq : primesIn 244749 245963 = primes89_8 := by
  unfold primes89_8
  exact primesIn_join_checked (a := 244749) (b := 244949) (c := 245963)
    (xs := segment89_8) (ys := primes89_9) (by decide) (by decide)
    segment89_8_eq primes89_9_eq

private def primes89_7 : List ℕ := segment89_7 ++ primes89_8

private theorem primes89_7_eq : primesIn 244549 245963 = primes89_7 := by
  unfold primes89_7
  exact primesIn_join_checked (a := 244549) (b := 244749) (c := 245963)
    (xs := segment89_7) (ys := primes89_8) (by decide) (by decide)
    segment89_7_eq primes89_8_eq

private def primes89_6 : List ℕ := segment89_6 ++ primes89_7

private theorem primes89_6_eq : primesIn 244349 245963 = primes89_6 := by
  unfold primes89_6
  exact primesIn_join_checked (a := 244349) (b := 244549) (c := 245963)
    (xs := segment89_6) (ys := primes89_7) (by decide) (by decide)
    segment89_6_eq primes89_7_eq

private def primes89_5 : List ℕ := segment89_5 ++ primes89_6

private theorem primes89_5_eq : primesIn 244149 245963 = primes89_5 := by
  unfold primes89_5
  exact primesIn_join_checked (a := 244149) (b := 244349) (c := 245963)
    (xs := segment89_5) (ys := primes89_6) (by decide) (by decide)
    segment89_5_eq primes89_6_eq

private def primes89_4 : List ℕ := segment89_4 ++ primes89_5

private theorem primes89_4_eq : primesIn 243949 245963 = primes89_4 := by
  unfold primes89_4
  exact primesIn_join_checked (a := 243949) (b := 244149) (c := 245963)
    (xs := segment89_4) (ys := primes89_5) (by decide) (by decide)
    segment89_4_eq primes89_5_eq

private def primes89_3 : List ℕ := segment89_3 ++ primes89_4

private theorem primes89_3_eq : primesIn 243749 245963 = primes89_3 := by
  unfold primes89_3
  exact primesIn_join_checked (a := 243749) (b := 243949) (c := 245963)
    (xs := segment89_3) (ys := primes89_4) (by decide) (by decide)
    segment89_3_eq primes89_4_eq

private def primes89_2 : List ℕ := segment89_2 ++ primes89_3

private theorem primes89_2_eq : primesIn 243549 245963 = primes89_2 := by
  unfold primes89_2
  exact primesIn_join_checked (a := 243549) (b := 243749) (c := 245963)
    (xs := segment89_2) (ys := primes89_3) (by decide) (by decide)
    segment89_2_eq primes89_3_eq

private def primes89_1 : List ℕ := segment89_1 ++ primes89_2

private theorem primes89_1_eq : primesIn 243349 245963 = primes89_1 := by
  unfold primes89_1
  exact primesIn_join_checked (a := 243349) (b := 243549) (c := 245963)
    (xs := segment89_1) (ys := primes89_2) (by decide) (by decide)
    segment89_1_eq primes89_2_eq

private def primes89_0 : List ℕ := segment89_0 ++ primes89_1

private theorem primes89_0_eq : primesIn 243149 245963 = primes89_0 := by
  unfold primes89_0
  exact primesIn_join_checked (a := 243149) (b := 243349) (c := 245963)
    (xs := segment89_0) (ys := primes89_1) (by decide) (by decide)
    segment89_0_eq primes89_1_eq

private def lengths89 : List ℕ := [4, 3, 3, 2, 2, 1, 1, 3, 4, 5, 5, 1, 4, 3, 2, 2, 4, 1, 2, 2, 2, 4, 1, 2, 1, 1, 1, 1, 2, 1, 2, 2, 1, 2, 4, 1, 1, 2, 4, 5, 2, 3, 2, 4, 2, 5, 1, 1, 1, 4, 4, 1, 3, 2, 2, 3, 1, 3, 2, 1, 3, 2, 2, 3, 2, 1, 1, 4, 1, 2, 1, 2, 1, 4, 1, 5, 2, 2, 1, 2, 4, 1, 3, 1, 5, 2, 3, 4, 1, 3, 3, 4, 1, 2, 1, 2, 1, 1, 4, 1]

theorem clusterBlock89 :
    VerifiedClusterBlock ⟨8700, 243149, some 243137⟩ ⟨8800, 245963, some 245941⟩ := by
  refine ⟨primes89_0, lengths89, primes89_0_eq, ?_, by decide +kernel⟩
  exact (encodedLengths_eq 8700 100 (by decide) (by decide +kernel)).trans (by decide +kernel)
