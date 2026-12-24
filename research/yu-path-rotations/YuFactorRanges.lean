import YuSmallFactors00
import YuSmallFactors01
import YuSmallFactors02
import YuSmallFactors03
import YuSmallFactors04
import YuSmallFactors05
import YuSmallFactors06
import YuSmallFactors07
import YuSmallFactors08
import YuSmallFactors09
import YuSmallFactors10
import YuSmallFactors11
import YuSmallFactors12
import YuSmallFactors13
import YuSmallFactors14
import YuSmallFactors15
import YuSmallFactors16
import YuSmallFactors17
import YuSmallFactors18
import YuSmallFactors19
import YuSmallFactors20
import YuSmallFactors21
import YuSmallFactors22
import YuSmallFactors23
import YuSmallFactors24
import YuSmallFactors25
import YuSmallFactors26
import YuSmallFactors27
import YuSmallFactors28
import YuSmallFactors29
import YuSmallFactors30
import YuSmallFactors31

namespace YuMore

private def GoodRange (lo hi : ℕ) : Prop := ∀ d, lo ≤ d → d < hi → 1 < Nat.gcd d smallProduct

private theorem mergeRange {a b c : ℕ} (left : GoodRange a b) (right : GoodRange b c) : GoodRange a c := by
  intro d lo hi
  rcases lt_or_ge d b with lt | ge
  · exact left d lo lt
  · exact right d ge hi

private theorem range2_130 : GoodRange 2 130 := by
  intro d lo hi
  have h := smallFactors2 ⟨d-2, by omega⟩
  simpa only [Nat.add_sub_of_le lo] using h

private theorem range130_258 : GoodRange 130 258 := by
  intro d lo hi
  have h := smallFactors130 ⟨d-130, by omega⟩
  simpa only [Nat.add_sub_of_le lo] using h

private theorem range258_386 : GoodRange 258 386 := by
  intro d lo hi
  have h := smallFactors258 ⟨d-258, by omega⟩
  simpa only [Nat.add_sub_of_le lo] using h

private theorem range386_514 : GoodRange 386 514 := by
  intro d lo hi
  have h := smallFactors386 ⟨d-386, by omega⟩
  simpa only [Nat.add_sub_of_le lo] using h

private theorem range514_642 : GoodRange 514 642 := by
  intro d lo hi
  have h := smallFactors514 ⟨d-514, by omega⟩
  simpa only [Nat.add_sub_of_le lo] using h

private theorem range642_770 : GoodRange 642 770 := by
  intro d lo hi
  have h := smallFactors642 ⟨d-642, by omega⟩
  simpa only [Nat.add_sub_of_le lo] using h

private theorem range770_898 : GoodRange 770 898 := by
  intro d lo hi
  have h := smallFactors770 ⟨d-770, by omega⟩
  simpa only [Nat.add_sub_of_le lo] using h

private theorem range898_1026 : GoodRange 898 1026 := by
  intro d lo hi
  have h := smallFactors898 ⟨d-898, by omega⟩
  simpa only [Nat.add_sub_of_le lo] using h

private theorem range1026_1154 : GoodRange 1026 1154 := by
  intro d lo hi
  have h := smallFactors1026 ⟨d-1026, by omega⟩
  simpa only [Nat.add_sub_of_le lo] using h

private theorem range1154_1282 : GoodRange 1154 1282 := by
  intro d lo hi
  have h := smallFactors1154 ⟨d-1154, by omega⟩
  simpa only [Nat.add_sub_of_le lo] using h

private theorem range1282_1410 : GoodRange 1282 1410 := by
  intro d lo hi
  have h := smallFactors1282 ⟨d-1282, by omega⟩
  simpa only [Nat.add_sub_of_le lo] using h

private theorem range1410_1538 : GoodRange 1410 1538 := by
  intro d lo hi
  have h := smallFactors1410 ⟨d-1410, by omega⟩
  simpa only [Nat.add_sub_of_le lo] using h

private theorem range1538_1666 : GoodRange 1538 1666 := by
  intro d lo hi
  have h := smallFactors1538 ⟨d-1538, by omega⟩
  simpa only [Nat.add_sub_of_le lo] using h

private theorem range1666_1794 : GoodRange 1666 1794 := by
  intro d lo hi
  have h := smallFactors1666 ⟨d-1666, by omega⟩
  simpa only [Nat.add_sub_of_le lo] using h

private theorem range1794_1922 : GoodRange 1794 1922 := by
  intro d lo hi
  have h := smallFactors1794 ⟨d-1794, by omega⟩
  simpa only [Nat.add_sub_of_le lo] using h

private theorem range1922_2050 : GoodRange 1922 2050 := by
  intro d lo hi
  have h := smallFactors1922 ⟨d-1922, by omega⟩
  simpa only [Nat.add_sub_of_le lo] using h

private theorem range2050_2178 : GoodRange 2050 2178 := by
  intro d lo hi
  have h := smallFactors2050 ⟨d-2050, by omega⟩
  simpa only [Nat.add_sub_of_le lo] using h

private theorem range2178_2306 : GoodRange 2178 2306 := by
  intro d lo hi
  have h := smallFactors2178 ⟨d-2178, by omega⟩
  simpa only [Nat.add_sub_of_le lo] using h

private theorem range2306_2434 : GoodRange 2306 2434 := by
  intro d lo hi
  have h := smallFactors2306 ⟨d-2306, by omega⟩
  simpa only [Nat.add_sub_of_le lo] using h

private theorem range2434_2562 : GoodRange 2434 2562 := by
  intro d lo hi
  have h := smallFactors2434 ⟨d-2434, by omega⟩
  simpa only [Nat.add_sub_of_le lo] using h

private theorem range2562_2690 : GoodRange 2562 2690 := by
  intro d lo hi
  have h := smallFactors2562 ⟨d-2562, by omega⟩
  simpa only [Nat.add_sub_of_le lo] using h

private theorem range2690_2818 : GoodRange 2690 2818 := by
  intro d lo hi
  have h := smallFactors2690 ⟨d-2690, by omega⟩
  simpa only [Nat.add_sub_of_le lo] using h

private theorem range2818_2946 : GoodRange 2818 2946 := by
  intro d lo hi
  have h := smallFactors2818 ⟨d-2818, by omega⟩
  simpa only [Nat.add_sub_of_le lo] using h

private theorem range2946_3074 : GoodRange 2946 3074 := by
  intro d lo hi
  have h := smallFactors2946 ⟨d-2946, by omega⟩
  simpa only [Nat.add_sub_of_le lo] using h

private theorem range3074_3202 : GoodRange 3074 3202 := by
  intro d lo hi
  have h := smallFactors3074 ⟨d-3074, by omega⟩
  simpa only [Nat.add_sub_of_le lo] using h

private theorem range3202_3330 : GoodRange 3202 3330 := by
  intro d lo hi
  have h := smallFactors3202 ⟨d-3202, by omega⟩
  simpa only [Nat.add_sub_of_le lo] using h

private theorem range3330_3458 : GoodRange 3330 3458 := by
  intro d lo hi
  have h := smallFactors3330 ⟨d-3330, by omega⟩
  simpa only [Nat.add_sub_of_le lo] using h

private theorem range3458_3586 : GoodRange 3458 3586 := by
  intro d lo hi
  have h := smallFactors3458 ⟨d-3458, by omega⟩
  simpa only [Nat.add_sub_of_le lo] using h

private theorem range3586_3714 : GoodRange 3586 3714 := by
  intro d lo hi
  have h := smallFactors3586 ⟨d-3586, by omega⟩
  simpa only [Nat.add_sub_of_le lo] using h

private theorem range3714_3842 : GoodRange 3714 3842 := by
  intro d lo hi
  have h := smallFactors3714 ⟨d-3714, by omega⟩
  simpa only [Nat.add_sub_of_le lo] using h

private theorem range3842_3970 : GoodRange 3842 3970 := by
  intro d lo hi
  have h := smallFactors3842 ⟨d-3842, by omega⟩
  simpa only [Nat.add_sub_of_le lo] using h

private theorem range3970_4097 : GoodRange 3970 4097 := by
  intro d lo hi
  have h := smallFactors3970 ⟨d-3970, by omega⟩
  simpa only [Nat.add_sub_of_le lo] using h

private theorem range2_258 : GoodRange 2 258 := mergeRange range2_130 range130_258

private theorem range258_514 : GoodRange 258 514 := mergeRange range258_386 range386_514

private theorem range514_770 : GoodRange 514 770 := mergeRange range514_642 range642_770

private theorem range770_1026 : GoodRange 770 1026 := mergeRange range770_898 range898_1026

private theorem range1026_1282 : GoodRange 1026 1282 := mergeRange range1026_1154 range1154_1282

private theorem range1282_1538 : GoodRange 1282 1538 := mergeRange range1282_1410 range1410_1538

private theorem range1538_1794 : GoodRange 1538 1794 := mergeRange range1538_1666 range1666_1794

private theorem range1794_2050 : GoodRange 1794 2050 := mergeRange range1794_1922 range1922_2050

private theorem range2050_2306 : GoodRange 2050 2306 := mergeRange range2050_2178 range2178_2306

private theorem range2306_2562 : GoodRange 2306 2562 := mergeRange range2306_2434 range2434_2562

private theorem range2562_2818 : GoodRange 2562 2818 := mergeRange range2562_2690 range2690_2818

private theorem range2818_3074 : GoodRange 2818 3074 := mergeRange range2818_2946 range2946_3074

private theorem range3074_3330 : GoodRange 3074 3330 := mergeRange range3074_3202 range3202_3330

private theorem range3330_3586 : GoodRange 3330 3586 := mergeRange range3330_3458 range3458_3586

private theorem range3586_3842 : GoodRange 3586 3842 := mergeRange range3586_3714 range3714_3842

private theorem range3842_4097 : GoodRange 3842 4097 := mergeRange range3842_3970 range3970_4097

private theorem range2_514 : GoodRange 2 514 := mergeRange range2_258 range258_514

private theorem range514_1026 : GoodRange 514 1026 := mergeRange range514_770 range770_1026

private theorem range1026_1538 : GoodRange 1026 1538 := mergeRange range1026_1282 range1282_1538

private theorem range1538_2050 : GoodRange 1538 2050 := mergeRange range1538_1794 range1794_2050

private theorem range2050_2562 : GoodRange 2050 2562 := mergeRange range2050_2306 range2306_2562

private theorem range2562_3074 : GoodRange 2562 3074 := mergeRange range2562_2818 range2818_3074

private theorem range3074_3586 : GoodRange 3074 3586 := mergeRange range3074_3330 range3330_3586

private theorem range3586_4097 : GoodRange 3586 4097 := mergeRange range3586_3842 range3842_4097

private theorem range2_1026 : GoodRange 2 1026 := mergeRange range2_514 range514_1026

private theorem range1026_2050 : GoodRange 1026 2050 := mergeRange range1026_1538 range1538_2050

private theorem range2050_3074 : GoodRange 2050 3074 := mergeRange range2050_2562 range2562_3074

private theorem range3074_4097 : GoodRange 3074 4097 := mergeRange range3074_3586 range3586_4097

private theorem range2_2050 : GoodRange 2 2050 := mergeRange range2_1026 range1026_2050

private theorem range2050_4097 : GoodRange 2050 4097 := mergeRange range2050_3074 range3074_4097

private theorem range2_4097 : GoodRange 2 4097 := mergeRange range2_2050 range2050_4097

theorem smallFactors {d : ℕ} (lo : 2 ≤ d) (hi : d ≤ 4096) :
    1 < Nat.gcd d smallProduct := range2_4097 d lo (Nat.lt_succ_of_le hi)

end YuMore
