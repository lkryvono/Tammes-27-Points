import N27.Last
import N27.More
import N27.Search

/-! # 27 points: the theorem from the two searches (worker D)

"No 28 points", the degrees and "every 3-cycle is a tile" are in N27/More, Pair, Degrees and Clique, everything behind the search in N27/Last.lean. -/

namespace N27
open Tammes

theorem tammes27_searches (search : SSearchD c0 4 7 (faces :: left)) (search8 : SSearch8 c0 left8) : Tammes27 :=
  tammes27_open none28 (both_searches search search8)

end N27
#print axioms N27.tammes27_searches
