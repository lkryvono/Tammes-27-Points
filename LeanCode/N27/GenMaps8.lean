import Tammes.GenShow
import N27.GenData8

/-! # The 40 triangulations with 27 vertices, one of them of degree 8, that the search leaves (written by work/C/genw/mkw8f.py; readable copy: work/C/data/lefte27.txt) -/

set_option maxRecDepth 100000
noncomputable section
namespace N27
open Tammes Tammes.Gen

/-- the maps -/
def left8 : List (List (Triple 27)) := mapsFrom 27 HH8 0 nH8

end N27
end
