import Tammes.LocCase
import N27.LocK
import N27.Main

/-! # 27 points: local uniqueness

A configuration with inner products at most `c` whose inner products on `edges` differ by at most `203 / 500000` from those of the reference (and with the same orientation of
the faces) is congruent to the reference. This is the field `unique` of `Rest27`. -/

namespace N27
open Tammes

theorem local_unique (c : ℝ) (X : Fin 27 → V) (H : IsX c X) : SUnique c X edges faces prod (203 / 500000) :=
  LocData.inst.unique_ref loc1 loc2 loc3 rfl H id (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num [LocData.inst])

end N27
#print axioms N27.local_unique
