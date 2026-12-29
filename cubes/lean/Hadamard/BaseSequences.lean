module

public import Hadamard.Yang

@[expose] public section

/-!
# Complementary sequences of small odd total length
-/

namespace Atlas.Bridge.Yang
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

/- Four sign sequences of lengths j+1, j+1, j, j. Minus signs are set
   bits, starting with bit zero. The witnesses for j ≤ 15 and j = 21, 23
   were found by finite search. The other nine are numerical examples
   from Đoković (arXiv:0903.4390, 1003.1454, 1008.2043). See the
   provenance notes in research-notes/Prior-work.md. -/

theorem base3 : HasBase 7 := sample 3 6 1 0 2 (by decide +kernel)
theorem base5 : HasBase 11 := sample 5 17 2 9 3 (by decide +kernel)
theorem base6 : HasBase 13 := sample 6 41 2 25 7 (by decide +kernel)
theorem base7 : HasBase 15 := sample 7 19 10 18 14 (by decide +kernel)
theorem base9 : HasBase 19 := sample 9 20 109 185 59 (by decide +kernel)
theorem base11 : HasBase 23 := sample 11 26 371 178 334 (by decide +kernel)
theorem base12 : HasBase 25 := sample 12 218 2169 653 273 (by decide +kernel)
theorem base14 : HasBase 29 := sample 14 6188 2537 597 4025 (by decide +kernel)
theorem base15 : HasBase 31 := sample 15 11235 15754 294 1622 (by decide +kernel)
theorem base18 : HasBase 37 := sample 18 249450 353472 81672 84144 (by decide +kernel)
theorem base21 : HasBase 43 := sample 21 28318 3186012 35602 468398 (by decide +kernel)
theorem base23 : HasBase 47 := sample 23 96154 13514088 106790 1772426 (by decide +kernel)
theorem base24 : HasBase 49 := sample 24 12812186 23713072 5440368 5822624 (by decide +kernel)
theorem base29 : HasBase 59 := sample 29 437447308 1005124972 116616708 125475892 (by decide +kernel)
theorem base30 : HasBase 61 := sample 30 1027713414 1414557132 243564852 532172310 (by decide +kernel)
theorem base33 : HasBase 67 := sample 33 3380210256 11127593912 7795507736 4344030862 (by decide +kernel)
theorem base34 : HasBase 69 := sample 34 16317177802 22721676480 1642445796 7782611506 (by decide +kernel)
theorem base36 : HasBase 73 := sample 36 66824070418 90826395576 19063377876 28075443744 (by decide +kernel)
theorem base38 : HasBase 77 := sample 38 244030172610 354267580264 111844697990 63890272844 (by decide +kernel)
theorem base39 : HasBase 79 := sample 39 345925968588 1091805454264 131972281088 75926849400 (by decide +kernel)

def indices : List ℕ := [3,5,6,7,9,11,12,14,15,18,21,23,24,29,30,33,34,36,38,39]

theorem bases {i : ℕ} (h : i ∈ indices) : HasBase (2*i+1) := by
   simp only [indices,List.mem_cons,List.not_mem_nil,or_false] at h
   rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
   · exact base3
   · exact base5
   · exact base6
   · exact base7
   · exact base9
   · exact base11
   · exact base12
   · exact base14
   · exact base15
   · exact base18
   · exact base21
   · exact base23
   · exact base24
   · exact base29
   · exact base30
   · exact base33
   · exact base34
   · exact base36
   · exact base38
   · exact base39

end
end Atlas.Bridge.Yang
