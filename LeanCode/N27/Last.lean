import N27.Main
import N27.Loc
import N27.Near
import N27.COut
import N27.CE

/-! # 27 points: what is open after the certificates (worker D)

The certificates exclude the 4268 triangulations of `left` and the 40 of `left8`, the triangulation of the reference leads to its neighbourhood, and there the reference is the only configuration.
Open are only "no 28 points" and the search. -/

namespace N27
open Tammes

theorem rest27 (none : SNone 28 c0) (search : SSearch c0 ((faces :: left) ++ left8)) : Rest27 (left ++ left8) (203 / 500000) where
  none := none
  search := search
  out l h := (List.mem_append.mp h).elim (out l) (outE l)
  near := near
  unique := local_unique

theorem tammes27_open (none : SNone 28 c0) (search : SSearch c0 ((faces :: left) ++ left8)) : Tammes27 := (rest27 none search).tammes27

end N27
#print axioms N27.tammes27_open
