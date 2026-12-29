module

public import Hadamard.Small
public import Hadamard.Certificates.N21
public import Hadamard.Certificates.N33
public import Hadamard.Certificates.N35
public import Hadamard.Certificates.N57
public import Hadamard.Certificates.N65
public import Hadamard.Certificates.N77
public import Hadamard.Certificates.N91
public import Hadamard.Certificates.N93
public import Hadamard.Certificates.N165
public import Hadamard.Certificates.N253
public import Hadamard.Certificates.N273

@[expose] public section

/-!
# Realization of the finite list of starting tables
-/

namespace Atlas.Bridge.Cover
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {X Y Z D E I J K : Type} {n m k r t p q : ℕ}

open ProjectiveCube (HasCube)
open Yang
set_option maxRecDepth 24000
set_option shiftLeft.threshold 1000000
set_option exponentiation.threshold 1000000
set_option maxHeartbeats 8000000
theorem full_stock : Stocked := by
   intro i h
   simp only [stock,List.mem_cons,List.not_mem_nil,or_false] at h
   rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
   · exact SixPack.dyadic (q:=7) (by decide +kernel) (by decide) 1 (by decide)
   · exact SixPack.cyclic CyclicCube.balanced21
   · exact SixPack.cyclic CyclicCube.balanced33
   · exact SixPack.cyclic CyclicCube.balanced35
   · exact SixPack.dyadic (q:=19) (by decide +kernel) (by decide) 1 (by decide)
   · exact SixPack.dyadic (q:=27) (by decide +kernel) (by decide) 1 (by decide)
   · exact SixPack.cyclic CyclicCube.balanced57
   · exact SixPack.cyclic CyclicCube.balanced65
   · exact SixPack.cyclic CyclicCube.balanced77
   · exact SixPack.cyclic CyclicCube.balanced91
   · exact SixPack.cyclic CyclicCube.balanced93
   · exact SixPack.dyadic (q:=27) (by decide +kernel) (by decide) 2 (by decide)
   · exact SixPack.dyadic (q:=59) (by decide +kernel) (by decide) 1 (by decide)
   · exact SixPack.dyadic (q:=71) (by decide +kernel) (by decide) 1 (by decide)
   · exact SixPack.cyclic CyclicCube.balanced165
   · exact SixPack.cyclic CyclicCube.balanced253
   · exact SixPack.cyclic CyclicCube.balanced273
   · exact SixPack.dyadic (q:=227) (by decide +kernel) (by decide) 1 (by decide)
   · exact SixPack.dyadic (q:=383) (by decide +kernel) (by decide) 1 (by decide)

end
end Atlas.Bridge.Cover
