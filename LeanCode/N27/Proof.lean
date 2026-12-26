import N27.Final
import N27.GenSearch
import N27.GenSearch8
import N27.Stars

/-! # 27 points: the theorem

Nothing is open any more: the prices of the stars are in `N27/Stars.lean` (the 82 classes of degrees without a search are excluded by them), the searches in `N27/GenSearch.lean` (degrees 4 to 7)
and `N27/GenSearch8.lean` (one vertex of degree 8), the exclusion of the triangulations in `N27/COut.lean` and `N27/CE.lean`, the way from the triangulation of the reference to its neighbourhood in
`N27/Near.lean`, local uniqueness in `N27/Loc.lean`. "No 28 points" is in `N27/More.lean`. -/

namespace N27
open Tammes

/-- **The search** for the degrees 4 to 7: every triangulation is one of the 4269 of the list -/
theorem search : SSearchD c0 4 7 (faces :: left) := search_geo stars N27.none geo

/-- **The Tammes problem for 27 points** -/
theorem tammes27 : Tammes27 := tammes27_searches search search8

end N27
#print axioms N27.tammes27
