import Mathlib
import Tammes.LeastDistance
import N27.Proof

/-!
# The Tammes problem for 27 points

The Tammes problem asks how `N` points have to be placed on the unit sphere of `ℝ³` so that the
least distance between two of the points is as large as possible. The distance is measured on the
sphere: it is the angle between the position vectors of the two points. This file states its
solution for `N = 27`: there is a best configuration, it is unique up to orthogonal
transformations and relabelling of the points, and its least distance is the angle
`40.6776006851…°` (`tammes_27_points`).

The definitions and the statement are the same as in `Showcase27.lean`. The proof uses the theorem
`N27.tammes27` of the library, which says the same in terms of inner products;
`Tammes.LeastDistance` translates it into angular distances.
-/

noncomputable section

namespace Tammes27

/-! ## Configurations and their least distance -/

/-- Three-dimensional Euclidean space. -/
abbrev Point := EuclideanSpace ℝ (Fin 3)

/-- Twenty-seven points on the unit sphere. The points have the labels `0, …, 26`, and `Y i` is
the point with the label `i`. -/
def IsConfiguration (Y : Fin 27 → Point) : Prop :=
  ∀ i, ‖Y i‖ = 1

/-- The distance of two points of the unit sphere, measured on the sphere: the angle between the
vectors `x` and `y`, in radians. Here `inner ℝ x y` is the inner product `⟨x, y⟩` of `ℝ³`. -/
def angularDistance (x y : Point) : ℝ :=
  Real.arccos (inner ℝ x y)

/-- The least distance of a configuration: the smallest of the distances of two points with
different labels. (`sInf S` is the greatest lower bound of the set `S` of real numbers. Here `S`
is finite and not empty, so that it is the smallest element of `S`.) -/
def leastDistance (Y : Fin 27 → Point) : ℝ :=
  sInf {d | ∃ i j, i ≠ j ∧ d = angularDistance (Y i) (Y j)}

/-- The points `Y i` and `Y j` touch each other: their distance is the least distance of the
configuration. -/
def IsContact (Y : Fin 27 → Point) (i j : Fin 27) : Prop :=
  angularDistance (Y i) (Y j) = leastDistance Y

/-- `Y` arises from `Z` by an orthogonal transformation and a permutation of the labels. Here
`Point ≃ₗᵢ[ℝ] Point` is the type of the linear isometries of `ℝ³` onto itself, that is, of the
orthogonal transformations, and `Equiv.Perm (Fin 27)` is the type of the permutations of the
labels `0, …, 26`. -/
def Congruent (Y Z : Fin 27 → Point) : Prop :=
  ∃ (U : Point ≃ₗᵢ[ℝ] Point) (σ : Equiv.Perm (Fin 27)),
    ∀ i, Y i = U (Z (σ i))

/-- `Z` is a configuration with the greatest possible least distance, and the configurations with
the same least distance are exactly its congruent copies. -/
def IsUniqueMaximizer (Z : Fin 27 → Point) : Prop :=
  IsConfiguration Z ∧ ∀ Y, IsConfiguration Y →
    leastDistance Y ≤ leastDistance Z ∧ (leastDistance Y = leastDistance Z ↔ Congruent Y Z)

/-- An angle `α`, given in radians, in degrees. -/
def inDegrees (α : ℝ) : ℝ :=
  α * 180 / Real.pi

/-! ## The maximizer in decimals -/

/-- Twenty-seven points with explicit decimal coordinates, which approximate the maximizer. The
coordinates are exact rational numbers, not floating-point numbers. Here `!₂[x, y, z]` is the
Euclidean vector with coordinates `(x, y, z)`, and `![x₀, …, x₂₆]` is the family with the entries
`x₀, …, x₂₆`. -/
def X₀ : Fin 27 → Point :=
  ![!₂[-0.426919776584, -0.240129374458, -0.871824172574],
    !₂[ 0.408909060008, -0.885069541786, -0.222362961946],
    !₂[-0.575331990915,  0.646386368110,  0.501176379483],
    !₂[-0.384770011919, -0.799491553320, -0.461264884961],
    !₂[-0.926919140471, -0.022262868980,  0.374600149083],
    !₂[-0.342452264908,  0.923422002917, -0.173257758235],
    !₂[ 0.490114932937,  0.859624238021, -0.144338220575],
    !₂[ 0.056476530815,  0.916521427603,  0.395978375940],
    !₂[-0.871948931242,  0.478289381593, -0.104615145947],
    !₂[ 0.870897144483, -0.480474829012,  0.103354256888],
    !₂[-0.463181315759,  0.076402270251,  0.882964190572],
    !₂[ 0.980560231687,  0.195614166307, -0.015386031815],
    !₂[ 0.079184650870,  0.721605278855, -0.687761304956],
    !₂[ 0.132647407905,  0.434377934197,  0.890909914334],
    !₂[ 0.686459556091,  0.387534787356, -0.615296730400],
    !₂[-0.911293956928, -0.158807239566, -0.379899440283],
    !₂[-0.549543882873,  0.426665837016, -0.718302014699],
    !₂[ 0.771733876446, -0.300187696149, -0.560637290079],
    !₂[ 0.144093589461, -0.257668221248,  0.955428765129],
    !₂[-0.156691074756, -0.972522161831,  0.172187548444],
    !₂[ 0.170780152616,  0.097772438248, -0.980446168737],
    !₂[ 0.664684462713,  0.581937664968,  0.468554286204],
    !₂[ 0.747680505679, -0.081421468500,  0.659048105903],
    !₂[-0.762453878897, -0.639283498466,  0.099903409075],
    !₂[ 0.394358618848, -0.749116402145,  0.532264873703],
    !₂[-0.408080184974, -0.590844573797,  0.695969289729],
    !₂[ 0.178843027557, -0.573368037824, -0.799540033204]]

/-- The 52 pairs of labels of points that touch each other in the maximizer, each with the smaller
label first. -/
def contacts : List (Fin 27 × Fin 27) :=
  [(0, 3), (0, 15), (0, 16), (0, 20), (0, 26), (1, 9), (1, 19), (1, 26), (2, 7), (2, 8), (2, 10),
   (3, 19), (3, 23), (3, 26), (4, 8), (4, 10), (4, 23), (5, 7), (5, 8), (5, 12), (6, 7), (6, 12),
   (6, 14), (6, 21), (7, 13), (8, 15), (8, 16), (9, 11), (9, 17), (9, 22), (9, 24), (10, 13),
   (10, 25), (11, 14), (11, 21), (12, 16), (12, 20), (13, 18), (13, 21), (14, 17), (14, 20),
   (15, 23), (17, 26), (18, 22), (18, 24), (18, 25), (19, 23), (19, 24), (19, 25), (20, 26),
   (21, 22), (23, 25)]

/-! ## Preparations for the proof -/

open Tammes.LeastDistance (degrees_between dist_eq_iff greatest least_congruent least_eq
  mem_list_of_card tableInner)

set_option maxHeartbeats 1000000 in
/-- The table of the library contains the same numbers, as integers with the unit `10⁻¹²`. -/
theorem X₀_eq (i : Fin 27) (k : Fin 3) : X₀ i k = (N27.table i k : ℝ) / 10 ^ 12 := by
  fin_cases i <;> fin_cases k <;> norm_num [X₀, N27.table]

/-- All pairs that are not in the list `contacts` have an inner product in the table that is
clearly smaller than the cosine of the least distance (integers with the unit `10⁻²⁴`). -/
theorem far : ∀ i j : Fin 27, i < j → (i, j) ∉ contacts →
    tableInner N27.table i j + 10 ^ 14 < 758389210776477 * 10 ^ 9 := by
  decide +kernel

/-! ## The main theorem -/

/-- **The Tammes problem for 27 points.** There is a configuration `X` with the following
properties.

* `X` is a configuration of 27 points on the unit sphere. No such configuration has a greater
  least distance, and a configuration `Y` has the same least distance exactly when it arises from
  `X` by an orthogonal transformation and a relabelling of the points.
* Every coordinate `X i k` of `X` agrees with the entry `X₀ i k` of the table up to `10⁻¹¹`. Here
  `i` runs through the labels `0, …, 26` of the points and `k` through the coordinates `0, 1, 2`.
* The least distance is `40.6776006851…` degrees, and its cosine is equal to `0.758389210776577`
  up to `1.1 · 10⁻¹³`.
* Two points of `X` have the least distance exactly when their pair of labels is in the list
  `contacts` of 52 pairs. -/
theorem tammes_27_points :
    ∃ X : Fin 27 → Point,
      IsUniqueMaximizer X ∧
      (∀ i k, |X i k - X₀ i k| < 1 / 10 ^ 11) ∧
      40.6776006851 < inDegrees (leastDistance X) ∧ inDegrees (leastDistance X) < 40.6776006852 ∧
      |Real.cos (leastDistance X) - 0.758389210776577| ≤ 1.1 / 10 ^ 13 ∧
      ∀ i j, i < j → (IsContact X i j ↔ (i, j) ∈ contacts) := by
  obtain ⟨c, X, lo, hi, sep, coord, card, unique⟩ := N27.tammes27
  -- the pairs with inner product `c` are those of the list
  have mem : ∀ i j, i < j → (inner ℝ (X i) (X j) = c ↔ (i, j) ∈ contacts) := fun i j h =>
    mem_list_of_card sep.1 coord (a := 758389210776477) (by push_cast; exact lo) card far h
  -- the least distance of `X` is `arccos c`
  have least : leastDistance X = Real.arccos c :=
    least_eq sep (a := 0) (b := 3) (by decide) ((mem 0 3 (by decide)).mpr (by decide))
  have h0 : -1 ≤ c := by linarith
  have h1 : c ≤ 1 := by linarith
  have cosine : Real.cos (leastDistance X) = c := by rw [least, Real.cos_arccos h0 h1]
  have degrees := degrees_between (d₁ := 40.6776006851) (d₂ := 40.6776006852)
    (r₁ := 0.7099580637666524) (r₂ := 0.7099580637676792) lo hi
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (by norm_num [Tammes.LeastDistance.cosSum]) (by norm_num [Tammes.LeastDistance.cosSum])
  refine ⟨X, ⟨sep.1, fun Y hY => ?_⟩, fun i k => ?_, ?_, ?_, ?_, fun i j h => ?_⟩
  · exact greatest h0 h1 least unique
      (fun Y _ h => least_congruent h) (a := 0) (b := 3) (by decide) hY
  · rw [X₀_eq]; exact coord i k
  · rw [least]; exact degrees.1
  · rw [least]; exact degrees.2
  · rw [cosine]; exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rw [IsContact, least, ← mem i j h]
    exact dist_eq_iff h0 h1 (sep.1 i) (sep.1 j)

end Tammes27

end

#print axioms Tammes27.tammes_27_points
