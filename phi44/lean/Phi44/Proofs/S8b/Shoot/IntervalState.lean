module

public import Phi44.Proofs.S8b.Shoot.Allowance
public import Phi44.Defs.S8b.BareDerivative
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Phi44.Proofs.S8b.Shoot.FlowExtend

/-! Induction data for a closed shooting interval and its open
neighborhood, with the running estimates restricted to the closed interval. -/

namespace Phi44.Proofs

open Set

variable {b Q M : ℕ} [NeZero b] [NeZero Q]

/-- At each retained mass the one-step recurrences for the three
coefficients are available at all of the earlier levels. -/
@[expose] public def ShootingRecurrences {θ : ℝ} (s : Stop b θ M) (g A : ℝ) (i : ℕ) (D : ℝ)
    (ν r gm : ℕ → ℝ → ℝ) (k : ℕ) (l : ℝ) : Prop :=
  let a := shootAllowance b g A i k
  let β := betaCoef b k (levelSide Q b M (k + 1)) (ν k l) (s.sched k)
  let z k := zCoord b k (ν k) (r k) l
  |gm (k + 1) l - (gm k l - β * gm k l ^ 2)| ≤ D * (gm k l ^ 3 + a * gm k l) ∧
  |z (k + 1) / z k - (1 - β * gm k l / 3)| ≤ D * (gm k l ^ 2 + a) ∧
  |ν (k + 1) l - ν k l| ≤ D * gm k l ^ 2

/-- The window, coordinates and estimates maintained on a shooting
interval for the induction on its upper level. -/
public structure ShootingInterval {θ : ℝ} (s : Stop b θ M) (cst : AdmConstants)
    (g K K' K'' A A' Cbar c C D : ℝ) (i j : ℕ) where
  α : ℝ
  β : ℝ
  lo : ℝ
  hi : ℝ
  ν : ℕ → ℝ → ℝ
  r : ℕ → ℝ → ℝ
  gm : ℕ → ℝ → ℝ
  interval : α < β
  left : lo < α
  right : β < hi
  massLower : -1 ≤ lo
  massUpper : hi ≤ 1
  wallSet : WallSet b Q M θ g s.n s.θ' i A Cbar K' j = Icc α β
  unique : UniqueFlowCoords b Q M θ g s.sched j (Ioo lo hi)
  coords : IsFlowCoords b Q M θ g s.sched j (Ioo lo hi) ν r gm
  smooth : ∀ m ≤ j, ContDiffOn ℝ 1 (ν m) (Ioo lo hi) ∧
    ContDiffOn ℝ 1 (r m) (Ioo lo hi) ∧ ContDiffOn ℝ 1 (gm m) (Ioo lo hi)
  window : ∀ m ≤ j, ∀ l ∈ Ioo lo hi,
    InWindow b m (levelSide Q b M m) cst (s.sched m) K K'' g (shootAllowance b g A i m)
      (flowEnergy b Q M l g m) (ν m l) (r m l) (gm m l)
  allowance : ∀ m ≤ j, m < i → ∀ l ∈ Ioo lo hi, shootAllowance b g A i m ≤ A' * gm m l
  monotone : StrictMonoOn (r j) (Icc α β)
  image : r j '' Icc α β = Icc (-shootAllowance b g A i j - K' * couplingScale g j ^ 2)
    (K' * couplingScale g j ^ 2)
  entry : ∀ l ∈ Icc α β,
    ν 0 l = 1 ∧ |gm 0 l / g - 1| ≤ 1 / 10 ∧ 1 / 2 ≤ zCoord b 0 (ν 0) (r 0) l ∧
    zCoord b 0 (ν 0) (r 0) l ≤ 2 ∧
    |zCoord b 0 (ν 0) (r 0) l - 1| + |gm 0 l / g - 1| ≤
      C * (g + s.sched 0 + shootAllowance b g A i 0)
  bounds : ∀ l ∈ Icc α β, ∀ m ≤ j,
    c * couplingScale g m ≤ gm m l ∧ gm m l ≤ C * couplingScale g m ∧ gm m l < 2 * g ∧
    c * (1 + g * m) ^ (-(1 / 3 : ℝ)) ≤ zCoord b m (ν m) (r m) l ∧ zCoord b m (ν m) (r m) l ≤ C ∧
    (1 / 4) * ((b : ℝ) ^ m) ^ 2 * zCoord b m (ν m) (r m) l ≤ deriv (r m) l ∧
    deriv (r m) l ≤ 2 * ((b : ℝ) ^ m) ^ 2 * zCoord b m (ν m) (r m) l ∧
    (∀ φ, DifferentiableAt ℝ (fun s => flowEnergy b Q M s g m φ) l) ∧
    DerivRemainderLE b m (levelSide Q b M m) cst.ϱ' (ν m l) (s.sched m)
      (bareDeriv b m (fun s => flowEnergy b Q M s g m) l) (K'' * gm m l * zCoord b m (ν m) (r m) l)
  steps : ∀ l ∈ Icc α β, ∀ k < j, ShootingRecurrences (Q := Q) s g A i D ν r gm k l

/-- The closed interval lies in the open interval where its coordinates
are unique. -/
public theorem ShootingInterval.closed_subset_open {θ g K K' K'' A A' Cbar c C D : ℝ}
    {s : Stop b θ M} {cst : AdmConstants} {i j : ℕ}
    (I : ShootingInterval (Q := Q) s cst g K K' K'' A A' Cbar c C D i j) :
    Icc I.α I.β ⊆ Ioo I.lo I.hi :=
  fun _ hl => ⟨I.left.trans_le hl.1, hl.2.trans_lt I.right⟩

/-- The old intervals enforce the earlier walls in the actual coordinate
family, by uniqueness. -/
public theorem ShootingInterval.walls {θ g K K' K'' A A' Cbar c C D : ℝ}
    {s : Stop b θ M} {cst : AdmConstants} {i j : ℕ}
    (I : ShootingInterval (Q := Q) s cst g K K' K'' A A' Cbar c C D i j)
    {l : ℝ} (hl : l ∈ Icc I.α I.β) {m : ℕ} (hm : m ≤ j) :
    -shootAllowance b g A i m - K' * couplingScale g m ^ 2 ≤ I.r m l ∧
      I.r m l ≤ K' * couplingScale g m ^ 2 := by
  have hl' : l ∈ WallSet b Q M θ g s.n s.θ' i A Cbar K' j := I.wallSet ▸ hl
  obtain ⟨ν, r, gm, hc, hlow, hhigh⟩ := hl'.2 m hm
  have hs := I.closed_subset_open hl
  have he : (ν, r, gm) = (I.ν m l, I.r m l, I.gm m l) :=
    (I.unique m hm l hs).unique hc (I.coords m hm l hs)
  have he' : r = I.r m l := congrArg (fun c : ℝ × ℝ × ℝ => c.2.1) he
  exact he' ▸ ⟨hlow, hhigh⟩

end Phi44.Proofs
