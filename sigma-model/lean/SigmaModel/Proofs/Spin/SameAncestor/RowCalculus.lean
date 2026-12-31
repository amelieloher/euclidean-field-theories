module

public import SigmaModel.Proofs.Obs.Trace.Star
public import SigmaModel.Proofs.Obs.Trace.RowMass

/-! Absolute convergence, mass and iterated common-centre contraction (L891–L897). -/

public section

namespace SigmaModel.SpinCommonRows

open ObsTrace ObsFold

theorem chain_abs {g : ℕ → StepGrid} {C : ℕ → Lattice → Lattice → ℝ}
    (hP : ∀ i, AbsBound ((g i).pred (C i))) (k m : ℕ) :
    AbsBound (predChain g C k m) := by
  induction m with
  | zero => exact absBound_one
  | succ m ih => exact (ih.mul (hP (k + m))).2

theorem chain_mass {g : ℕ → StepGrid} {C : ℕ → Lattice → Lattice → ℝ}
    (hP : ∀ i, AbsBound ((g i).pred (C i)))
    (hMass : ∀ i x, HasSum ((g i).pred (C i) x) 1) (k m : ℕ) (x : Lattice) :
    HasSum (predChain g C k m x) 1 := by
  induction m with
  | zero => exact delta_mass x
  | succ m ih =>
    have hh := kerMul_mass (chain_abs hP k m) (hP (k + m)) (hMass (k + m)) x
    rwa [ih.tsum_eq] at hh

theorem contract_iterate {g : ℕ → StepGrid} {C : ℕ → Lattice → Lattice → ℝ}
    {c B ρ : ℝ} (hP : ∀ i, AbsBound ((g i).pred (C i)))
    (hMass : ∀ i x, HasSum ((g i).pred (C i) x) 1)
    (hRow : ∀ k m x, StarLe c (ancestor g k x m) (predChain g C k m x) B)
    (hStep : ∀ i z f t, StarLe c z f t → HasSum f 0 →
      StarLe c ((g i).index z) (fun Y => ∑' y, f y * (g i).pred (C i) y Y) (ρ * t))
    (k j : ℕ) (x y : Lattice) (hxy : ancestor g k x j = ancestor g k y j) (h : ℕ) :
    ancestor g k x (j + h) = ancestor g k y (j + h) ∧
    StarLe c (ancestor g k x (j + h))
      (fun z => predChain g C k (j + h) x z - predChain g C k (j + h) y z)
      ((B + B) * ρ ^ h) := by
  induction h with
  | zero =>
    simp only [Nat.add_zero, pow_zero, mul_one]
    exact ⟨hxy, star_sub (hRow k j x) (hxy ▸ hRow k j y)⟩
  | succ h ih =>
    let m := j + h
    let T := predChain g C k m
    let P := (g (k + m)).pred (C (k + m))
    have hm : HasSum (fun z => T x z - T y z) 0 := by
      simpa only [sub_self] using (chain_mass hP hMass k m x).sub (chain_mass hP hMass k m y)
    have hh := hStep (k + m) (ancestor g k x m) _ _ ih.2 hm
    have he (Y : Lattice) :
        (∑' z, (T x z - T y z) * P z Y) =
          predChain g C k (m + 1) x Y - predChain g C k (m + 1) y Y := by
      simp only [sub_mul]
      rw [(((chain_abs hP k m).mul (hP (k + m))).1 x Y).of_norm.tsum_sub
        (((chain_abs hP k m).mul (hP (k + m))).1 y Y).of_norm]
      rfl
    constructor
    · exact congrArg ((g (k + m)).index) ih.1
    · change StarLe c ((g (k + m)).index (ancestor g k x m))
        (fun Y => predChain g C k (m + 1) x Y - predChain g C k (m + 1) y Y)
        ((B + B) * ρ ^ (h + 1))
      rw [← funext he]
      convert hh using 1
      rw [pow_succ]
      ring

end SigmaModel.SpinCommonRows
