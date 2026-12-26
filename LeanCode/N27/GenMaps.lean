import Tammes.GenShow
import N27.GenData
import N27.Base

/-! # The 4269 triangulations with 27 vertices that the search leaves

Map 0 is the triangulation `N27.faces` of the reference. The other 4268 maps are to be excluded one by one.
Written by work/C/genw/mkall27.py; readable copy: work/C/data/leftw27.txt; the numeral `HH` is in N27/GenData.lean. -/

set_option maxRecDepth 100000
noncomputable section
namespace N27
open Tammes Tammes.Gen

/-- the maps 1 to 4268 -/
def left : List (List (Triple 27)) := mapsFrom 27 HH 1 4268
theorem map0 : mapOf 27 (hullAt (24 * fc 27) HH 0) = faces := by decide +kernel
theorem all_maps : mapsFrom 27 HH 0 nH = faces :: left := maps_cons map0

end N27
end
