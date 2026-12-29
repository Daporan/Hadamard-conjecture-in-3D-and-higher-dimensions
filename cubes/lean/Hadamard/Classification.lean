module

public import Hadamard.Intervals
public import Hadamard.Stock

@[expose] public section

/-!
# From odd half-orders to all positive even sides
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

/-- The uniform large-order construction and the checked finite coverage meet. -/
theorem every_odd (hn : Odd n) : HasCube (2*n) := by
   by_cases e : 1000000≤n
   · exact large e
   exact finish (((narrow_ok pool_ok queue_ok).merge (broad_ok pool_ok)).merge
      (fill_ok full_stock)) all_bits hn (by omega)

theorem every_even (hn : 0<n) (he : Even n) : HasCube n :=
   ProjectiveCube.all_even_of_twice_odd (fun _ => every_odd) hn he

end
end Atlas.Bridge.Cover
