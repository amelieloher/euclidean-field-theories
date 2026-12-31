module

public import SigmaModel.Proofs.Obs.EdgeMap.Metric
public import SigmaModel.Proofs.Step.Array.Polynomial

/-! Fine differences of products of localized scalar functions (L975–L980). -/

public section

namespace SigmaModel.ObsEdgeMap

/-- Finite differences are additive. -/
theorem latticeDiff_add (ds : List (Fin 2)) (f g : Lattice → ℝ) (x : Lattice) :
    latticeDiff ds (fun y => f y + g y) x = latticeDiff ds f x + latticeDiff ds g x := by
  induction ds generalizing f g with
  | nil => rfl
  | cons i ds ih =>
    simp only [latticeDiff]
    have he : (fun y => f (y + unitStep i) + g (y + unitStep i) - (f y + g y)) =
        fun y => (f (y+unitStep i)-f y) + (g (y+unitStep i)-g y) := by
      funext y; ring
    rw [he, ih]

/-- One fine displacement costs at most one unit in a coarse exponential weight. -/
theorem fine_shift_exp {g : StepGrid} (hg : g.IsLawful) {a : ℝ} (ha : 0 ≤ a)
    (x Y : Lattice) (i : Fin 2) :
    Real.exp (-a*(g.centreDist (x+unitStep i) Y/g.side)) ≤
      Real.exp a * Real.exp (-a*(g.centreDist x Y/g.side)) := by
  have h := fine_triangle hg x (x+unitStep i) Y
  rw [show x-(x+unitStep i) = -unitStep i by abel, ObsTorus.euclNorm_neg] at h
  have hi : euclNorm (unitStep i) = 1 := by
    fin_cases i <;> simp [euclNorm, unitStep]
  rw [hi] at h
  have hs : (1:ℝ) ≤ g.side := by exact_mod_cast Nat.succ_le_of_lt hg.side_pos
  have hd : (1:ℝ) / g.side ≤ 1 := (div_le_one (by linarith : (0:ℝ)<g.side)).mpr hs
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith only [mul_le_mul_of_nonneg_left (show g.centreDist x Y / g.side ≤
    1 + g.centreDist (x + unitStep i) Y / g.side by linarith) ha]

/-- The discrete product rule retains one factor of the difference scale per derivative. -/
theorem product_diff_exp {g : StepGrid} (hg : g.IsLawful) {a s : ℝ}
    (ha : 0 ≤ a) (hs : 0 ≤ s) (Y Z : Lattice) (ds : List (Fin 2))
    (f k : Lattice → ℝ) {b d : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hf : ∀ es : List (Fin 2), es.length ≤ ds.length → ∀ x,
      |latticeDiff es f x| ≤ b*s^es.length*Real.exp (-a*(g.centreDist x Y/g.side)))
    (hk : ∀ es : List (Fin 2), es.length ≤ ds.length → ∀ x,
      |latticeDiff es k x| ≤ d*s^es.length*Real.exp (-a*(g.centreDist x Z/g.side)))
    (x : Lattice) :
    |latticeDiff ds (fun z => f z*k z) x| ≤
      (2*Real.exp a)^ds.length*b*d*s^ds.length*
        Real.exp (-a*(g.centreDist x Y/g.side))*Real.exp (-a*(g.centreDist x Z/g.side)) := by
  induction ds generalizing f k b d with
  | nil =>
    simp only [latticeDiff, List.length_nil, pow_zero, one_mul, mul_one, abs_mul]
    have h1 := hf [] (by simp) x
    have h2 := hk [] (by simp) x
    simp only [latticeDiff, List.length_nil, pow_zero, mul_one] at h1 h2
    exact (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)).trans_eq (by ring)
  | cons i ds ih =>
    let f' z := f (z+unitStep i)-f z
    let k' z := k (z+unitStep i)-k z
    let k₁ z := k (z+unitStep i)
    have hf' (es : List (Fin 2)) (he : es.length ≤ ds.length) (z : Lattice) :
        |latticeDiff es f' z| ≤ (b*s)*s^es.length*Real.exp (-a*(g.centreDist z Y/g.side)) := by
      have h := hf (i::es) (by simp; omega) z
      change |latticeDiff es f' z| ≤ _ at h
      exact h.trans_eq (by simp only [List.length_cons, pow_succ]; ring)
    have hk' (es : List (Fin 2)) (he : es.length ≤ ds.length) (z : Lattice) :
        |latticeDiff es k' z| ≤ (d*s)*s^es.length*Real.exp (-a*(g.centreDist z Z/g.side)) := by
      have h := hk (i::es) (by simp; omega) z
      change |latticeDiff es k' z| ≤ _ at h
      exact h.trans_eq (by simp only [List.length_cons, pow_succ]; ring)
    have hk₁ (es : List (Fin 2)) (he : es.length ≤ ds.length) (z : Lattice) :
        |latticeDiff es k₁ z| ≤ (d*Real.exp a)*s^es.length*
          Real.exp (-a*(g.centreDist z Z/g.side)) := by
      have heq : k₁ = fun y => k (unitStep i+y) := by funext y; simp [k₁, add_comm]
      rw [heq, PredictionArray.latticeDiff_translate, add_comm (unitStep i) z]
      refine (hk es (by simp; omega) _).trans ?_
      exact (mul_le_mul_of_nonneg_left (fine_shift_exp hg ha z Z i)
        (by positivity : 0 ≤ d*s^es.length)).trans_eq (by ring)
    have h1 := ih f' k₁ (by positivity : 0 ≤ b*s)
      (by positivity : 0 ≤ d*Real.exp a) hf' hk₁
    have h2 := ih f k' hb (by positivity : 0 ≤ d*s)
      (fun es he z => hf es (by simp; omega) z) hk'
    have heq : (fun z => f (z+unitStep i)*k (z+unitStep i)-f z*k z) =
        fun z => f' z*k₁ z + f z*k' z := by
      funext z; dsimp [f', k₁, k']; ring
    simp only [latticeDiff, heq, latticeDiff_add]
    refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
    simp only [List.length_cons, pow_succ]
    let W := (2*Real.exp a)^ds.length*b*d*(s^ds.length*s)*
      Real.exp (-a*(g.centreDist x Y/g.side))*Real.exp (-a*(g.centreDist x Z/g.side))
    have he : 1 ≤ Real.exp a := Real.one_le_exp ha
    calc
      _ = W * (Real.exp a + 1) := by dsimp [W]; ring
      _ ≤ W * (2*Real.exp a) := mul_le_mul_of_nonneg_left (by linarith) (by
        dsimp [W]; positivity)
      _ = _ := by dsimp [W]; ring

end SigmaModel.ObsEdgeMap
