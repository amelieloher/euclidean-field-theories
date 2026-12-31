module

public import SigmaModel.Proofs.Gap.SeamIncrement.Axis
public import SigmaModel.Proofs.Gap.SeamIncrement.Match
public import SigmaModel.Proofs.Gap.SeamIncrement.Sampling

/-! # Mesh coordinates under the seam match, P2:L5821–5823. -/

public section

namespace SigmaModel.GapSeamIncrement

open Cal Compact CompactInitialGrid

variable {K R R' n : ℕ}

/-- A natural coordinate pair projected to the square torus of side `w`. -/
@[expose] def gridPoint (w a b : ℕ) : Site w w := (a, b)

theorem gridPoint_add (w a b c d : ℕ) :
    gridPoint w (a+c) (b+d) = gridPoint w a b + gridPoint w c d := by
  simp [gridPoint]

/-- Offsets of the matching mesh coordinates, allowing wrapping on the reference. -/
@[expose] def vertexMap (K R R' : ℕ) (b : ℕ × ℕ) (y : Site (R/K) (R/K)) :
    Site (R'/K) (R'/K) := moveSite _ y + gridPoint _ b.1 b.2

@[expose] def meshShift (K R R' : ℕ) (b : ℕ × ℕ) : Site R' R' :=
  (((K * b.1 : ℕ) : ℤ) - (R % K : ℕ), ((K * b.2 : ℕ) : ℤ) - (R % K : ℕ)) |>.map
    Int.cast Int.cast

/-- The spin coordinates use the same mesh offsets and remove the exceptional width. -/
@[expose] def spinMap (K R R' : ℕ) (b : ℕ × ℕ) (x : Site R R) : Site R' R' :=
  moveSite _ x + meshShift K R R' b

theorem vertexMap_coord (b : ℕ × ℕ) {a c : ℕ} (ha : a < R/K) (hc : c < R/K) :
    vertexMap K R R' b (gridPoint _ a c) = gridPoint _ (a+b.1) (c+b.2) := by
  simp [vertexMap, moveSite, gridPoint, ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hc]

theorem vertexMap_injective [NeZero (R/K)] (h : R/K ≤ R'/K) (b : ℕ × ℕ) :
    Function.Injective (vertexMap K R R' b) :=
  fun _ _ he => moveSite_injective h (add_right_cancel he)

theorem spinMap_coord {x : ZMod R} {j t : ℕ}
    (hx : x.val = K*j + R%K + t) (c : ℕ) :
    (x.val : ZMod R') + (((K*c : ℕ) : ℤ) - (R%K : ℕ) : ℤ) =
      ((K*(j+c)+t : ℕ) : ZMod R') := by
  rw [hx]
  push_cast
  rw [← Int.natCast_emod, Int.cast_natCast]
  ring

theorem spinMap_gridPoint (b : ℕ × ℕ) {j k p q : ℕ}
    (hx : K*j + R%K + p < R) (hy : K*k + R%K + q < R) :
    spinMap K R R' b (gridPoint _ (K*j+R%K+p) (K*k+R%K+q)) =
      gridPoint _ (K*(j+b.1)+p) (K*(k+b.2)+q) := by
  apply Prod.ext
  · exact spinMap_coord (ZMod.val_natCast_of_lt hx) b.1
  · exact spinMap_coord (ZMod.val_natCast_of_lt hy) b.2

theorem full_val (hR' : R' = K * (R'/K)) [NeZero (R'/K)] {j t : ℕ} (ht : t < K) :
    ((K * j + t : ℕ) : ZMod R').val = K*(j % (R'/K)) + t := by
  rw [ZMod.val_natCast]
  conv_lhs => rw [show R' = K * (R'/K) from hR']
  exact regular_period_coords (NeZero.pos _) ht

theorem full_mod (hR' : R' = K * (R'/K)) : R' % K = 0 := by
  conv_lhs => rw [show R' = K * (R'/K) from hR']
  exact Nat.mul_mod_right _ _

theorem sideLen_regular {a c : ℕ} (ha : 0 < a) (hc : 0 < c)
    (ha' : a < R/K) (hc' : c < R/K) (i : Fin 2) :
    sideLen (R := R) (K := K) (gridPoint _ a c) i = K := by
  fin_cases i
  · simp [sideLen, axisWidth, gridPoint, ZMod.val_natCast_of_lt ha', ha.ne']
  · simp [sideLen, axisWidth, gridPoint, ZMod.val_natCast_of_lt hc', hc.ne']

theorem sideLen_full (hR' : R' = K * (R'/K)) (y : Site (R'/K) (R'/K)) (i : Fin 2) :
    sideLen (K := K) y i = K := by
  simp [sideLen, axisWidth, full_mod hR']

theorem gridPoint_step_zero (w a b : ℕ) :
    gridPoint w a b + step w w 0 = gridPoint w (a+1) b := by
  simp [step, gridPoint]

theorem gridPoint_step_one (w a b : ℕ) :
    gridPoint w a b + step w w 1 = gridPoint w a (b+1) := by
  simp [step, gridPoint]

theorem cell_at_gridPoint (hR' : R' = K * (R'/K))
    {z : Vertices R K n} {z' : Vertices R' K n} {b : ℕ × ℕ} {a c : ℕ}
    (ha : 0 < a) (hc : 0 < c) (ha' : a+1 < R/K) (hc' : c+1 < R/K)
    (hv : ∀ i j : ℕ, a ≤ i → i ≤ a+1 → c ≤ j → j ≤ c+1 →
      z (gridPoint _ i j) = z' (gridPoint _ (i+b.1) (j+b.2))) :
    CellAgreement z z' (gridPoint _ a c) (gridPoint _ (a+b.1) (c+b.2)) := by
  constructor
  · intro i
    rw [sideLen_regular ha hc (by omega) (by omega), sideLen_full hR']
  · rw [gridPoint_step_one, sideLen_regular ha (by omega) (by omega) hc',
      sideLen_full hR']
  · rw [gridPoint_step_zero, sideLen_regular (by omega) hc ha' (by omega),
      sideLen_full hR']
  · exact hv a c le_rfl (by omega) le_rfl (by omega)
  · simp only [gridPoint_step_zero, add_right_comm _ b.1 1]
    exact hv (a+1) c (by omega) le_rfl le_rfl (by omega)
  · simp only [gridPoint_step_one, add_right_comm _ b.2 1]
    exact hv a (c+1) le_rfl (by omega) (by omega) le_rfl
  · simp only [gridPoint_step_zero, gridPoint_step_one,
      add_right_comm _ b.1 1, add_right_comm _ b.2 1]
    exact hv (a+1) (c+1) (by omega) le_rfl (by omega) le_rfl

theorem actual_read_coords (hK : 0 < K) {j p : ℕ} (hj : 0 < j) (hj' : j < R/K)
    (hp : p < K) (hx : K*j + R%K+p < R) :
    let x : ZMod R := (K*j + R%K+p : ℕ)
    let y : ZMod (R/K) := axisCell K R x.val
    y = (j : ZMod (R/K)) ∧ x.val - terminalStart K R y.val = p := by
  dsimp only
  rw [ZMod.val_natCast_of_lt hx, regular_axisCell hK hj hp, ZMod.val_natCast_of_lt hj',
    terminalStart, ite_eq_right hj.ne']
  exact ⟨rfl, by omega⟩

theorem reference_read_coords (hK : 0 < K) (hR' : R' = K*(R'/K)) [NeZero (R'/K)]
    {j p : ℕ} (hp : p < K) :
    let x : ZMod R' := (K*j+p : ℕ)
    let y : ZMod (R'/K) := axisCell K R' x.val
    y = (j : ZMod (R'/K)) ∧ x.val - terminalStart K R' y.val = p := by
  dsimp only
  rw [full_val hR' hp, show axisCell K R' (K*(j % (R'/K))+p) = j % (R'/K) from by
    exact (congrArg (fun s => axisCell K s (K*(j % (R'/K))+p)) hR').trans (full_axisCell hK hp)]
  rw [← ZMod.val_natCast, ZMod.natCast_zmod_val, ZMod.val_natCast, terminalStart, full_mod hR']
  simp

theorem output_gridPoint (hK : 0 < K) (hR' : R' = K*(R'/K)) [NeZero (R'/K)]
    (S : Samplers n) {z : Vertices R K n} {z' : Vertices R' K n} {b : ℕ × ℕ}
    {a c p q : ℕ} (ha : 0 < a) (hc : 0 < c) (ha' : a < R/K) (hc' : c < R/K)
    (hp : p < K) (hq : q < K) (hx : K*a+R%K+p < R) (hy : K*c+R%K+q < R)
    (h : CellAgreement z z' (gridPoint _ a c) (gridPoint _ (a+b.1) (c+b.2))) :
    Cal.output S z (gridPoint _ (K*a+R%K+p) (K*c+R%K+q)) =
      Cal.output S z' (gridPoint _ (K*(a+b.1)+p) (K*(c+b.2)+q)) := by
  obtain ⟨h₀, hp'⟩ := actual_read_coords hK ha ha' hp hx
  obtain ⟨h₁, hq'⟩ := actual_read_coords hK hc hc' hq hy
  obtain ⟨h₂, hp''⟩ := reference_read_coords hK hR' (j := a+b.1) hp
  obtain ⟨h₃, hq''⟩ := reference_read_coords hK hR' (j := c+b.2) hq
  simp only [Cal.output, owner, gridPoint] at *
  rw [hp', hq', hp'', hq'', h₀, h₁, h₂, h₃]
  exact h.output S p q

theorem axis_aligned [NeZero R] (hK : 0 < K) (hR' : R' = K*(R'/K)) [NeZero (R'/K)]
    {x : ZMod R} {b : ℕ} (hx : K+R%K ≤ x.val) :
    x.val ∈ terminalAxis K R ↔
      ((x.val : ZMod R') + (((K*b : ℕ) : ℤ) - (R%K : ℕ) : ℤ)).val ∈ terminalAxis K R' := by
  obtain ⟨hj, hj', ht, he⟩ := regular_coords hK x.val_lt hx
  rw [spinMap_coord he, full_val hR' ht]
  have hLeft := (congrArg (· ∈ terminalAxis K R) he).trans (terminalAxis_regular hK hj hj' ht).eq
  have hRight := (congrArg (K * ((axisCell K R x.val + b) % (R'/K)) +
    (x.val - R%K) % K ∈ terminalAxis K ·) hR').trans
      (terminalAxis_full hK (Nat.mod_lt _ (NeZero.pos _)) ht).eq
  rw [hLeft, hRight]

end SigmaModel.GapSeamIncrement
