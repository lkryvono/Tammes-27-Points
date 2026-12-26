import Tammes.RefCase
import N27.RefData
import N27.Statement

/-! # 27 points: the reference configuration exists

Everything in `Tammes27` except the uniqueness. -/

namespace N27
open Tammes Tammes.RefK
open scoped RealInnerProductSpace

/-- `c`, `X` is the reference: near the table, inner product `c` exactly on the 52 contacts `refData.K`, less on all other pairs. -/
abbrev IsX (c : ℝ) (X : Fin 27 → V) : Prop := IsRef table refData.K [] 758389210776477 758389210776678 c X

theorem table_eq : ∀ (i : Fin 27) (m : Fin 3), table i m = at2 refData.T i m := by decide +kernel

theorem exists_X : ∃ (c : ℝ) (X : Fin 27 → V), IsX c X := refData.exists_ref refData_ok (N := 27) rfl table_eq

variable {c : ℝ} {X : Fin 27 → V}

theorem IsX.sepc (H : IsX c X) : Sep c X := IsRef.sepc H id (by decide)
theorem IsX.contacts (H : IsX c X) : {p : Fin 27 × Fin 27 | p.1 < p.2 ∧ ⟪X p.1, X p.2⟫ = c}.ncard = 52 :=
  IsRef.card H id (by decide) (by decide +kernel)

/-- the theorem follows from the uniqueness -/
theorem tammes27_of_unique (u : ∀ (c : ℝ) (X : Fin 27 → V), IsX c X → ∀ Y : Fin 27 → V, Sep c Y → Congruent Y X) : Tammes27 := by
  obtain ⟨c, X, H⟩ := exists_X
  exact ⟨c, X, by exact_mod_cast H.lo, by exact_mod_cast H.hi, H.sepc, H.tab, H.contacts, u c X H⟩

end N27
#print axioms N27.tammes27_of_unique
