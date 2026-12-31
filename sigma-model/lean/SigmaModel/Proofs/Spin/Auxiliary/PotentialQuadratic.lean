module

public import SigmaModel.Defs.Spin.Auxiliary
public import SigmaModel.Proofs.Lift.FlatCost.Graph
public import SigmaModel.Proofs.Lift.FlatScore.JetBounds
import SigmaModel.Proofs.Lift.FlatCost.LocalSlice
import SigmaModel.Proofs.Lift.FlatScore.KineticIdentity
import SigmaModel.Proofs.Loc.Score.Contraction
import SigmaModel.Proofs.Obs.TorusStep.TorusStep
import SigmaModel.Proofs.Obs.Energy.PrecisionKernel
import SigmaModel.Proofs.Lift.FlatScore.FoldedKinetic
import SigmaModel.Proofs.Lift.Chart.Kernel
import SigmaModel.Proofs.Lift.Chart.Fourier
import SigmaModel.Proofs.Spin.Smoothing.Kernel

/-!
# Quadratic cancellation for `SpinAuxPotentialBound.Stmt`
L3297–L3301 and L3322–L3326.
-/

public section

open scoped Matrix RealInnerProductSpace

namespace SigmaModel.SpinAuxPotential

open LiftFlat

noncomputable section

/-- The kinetic quadratic and the exact residual in graph coordinates. -/
theorem kinetic_graph {X : Type} [Fintype X] {n : ℕ}
    (K : X → X → ℝ) (t : ℝ) (e : Sph n) (u : X → Amb n)
    (hK : ∀ x, ∑ y, K x y = 0) (hs : ∀ x y, K x y = K y x)
    (hu : ∀ x, inner ℝ (e : Amb n) (u x) = 0)
    (ht : ∀ x, 0 ≤ 1 - t ^ 2 * ‖u x‖ ^ 2) :
    let q := fun x => graphHeight (t ^ 2) (u x) • (e : Amb n) + t • u x
    let d := fun x => heightDefect (t ^ 2) (u x)
    (∑ x, ∑ y, K x y * inner ℝ (q x) (q y)) =
      t ^ 2 * (∑ x, ∑ y, K x y * inner ℝ (u x) (u y)) +
        t ^ 4 * (∑ x, ∑ y, K x y * (d x * d y)) := by
  intro q d
  have hq (x : X) : q x = (e : Amb n) + t • u x + (t ^ 2 * d x) • (e : Amb n) := by
    dsimp only [q, d]
    rw [height_eq (ht x), add_smul, one_smul]
    abel
  have h := LiftFlatScore.kinetic_defect K t (fun _ => (e : Amb n)) u q d
    (fun _ _ => 0) hK hs (fun _ => by simp) hu hq (fun _ _ => by simp)
  have ho : ∀ x, inner ℝ (u x) (e : Amb n) = 0 := by
    intro x
    rw [real_inner_comm]
    exact hu x
  have he : inner ℝ (e : Amb n) (e : Amb n) = 1 := by
    simp
  simp only [he, ho, norm_zero, inner_zero_left, inner_zero_right, mul_zero,
    pow_two (0 : ℝ), zero_div, sub_zero, add_zero, zero_add, mul_one,
    Finset.sum_const_zero, mul_sub, Finset.sum_sub_distrib] at h
  simp only [hK, Finset.sum_const_zero, sub_zero] at h
  exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)

/-- The folded Gram operator is the folded form plus the observation Gram.
Its identification uses the two left-inverse identities for the same covariance. -/
theorem folded_gram {G H : Type} [AddCommGroup G] [AddCommGroup H]
    [Fintype G] [DecidableEq G] (T : Periods G) (U : Periods H)
    {g : StepGrid} {A : ℕ → ℝ} {F : FormClass} {c₀ c B : ℝ}
    {O : StepOps Lattice Lattice} {κ : Lattice → ℝ} {C : Lattice → Lattice → ℝ}
    {ε ε' : EdgeCoef} (hc : 0 < c) (h : O.IsRegularStep g A F c₀ c B κ C ε ε')
    (hTU : T.IsCoarse g U) :
    let D := O.fold T U
    D.gram T.step c₀ = fun x y =>
      foldKernel T.lift T.proj (convKer κ) x y + kerMul (kerT D.avg) D.avg x y := by
  intro D
  let J := fun x y => foldKernel T.lift T.proj (convKer κ) x y +
    kerMul (kerT D.avg) D.avg x y
  have hQ : D.avg = foldKernel U.lift T.proj g.avg := by
    change foldKernel U.lift T.proj O.avg = _
    rw [h.step.2.2.1]
  have hCov : D.cov = foldKernel T.lift T.proj C := by
    change foldKernel T.lift T.proj O.cov = _
    rw [h.step.1]
  have hJ : kerMul D.cov J = kerOne := by
    simpa only [hCov, hQ, J] using
      (LocScore.foldedNormalEquations T U h.grid h.form h.cov hTU).1
  obtain ⟨a, K, ha, hK⟩ := h.cov.decay
  have hExact : D.IsExact T.step U.step c₀ :=
    (TorusStep.proof O g c₀ c B a K G H T U hc ha h.grid.lawful h.step.2.2.1
      h.exact h.bounded h.covariant ⟨C, ε, ε', h.step, hK,
        fun x y Z => ObsFold.cov_translate h.grid h.form h.cov Z x y⟩ hTU).1
  have matrix_left {P : G → G → ℝ} (hP : kerMul D.cov P = kerOne) :
      Matrix.of D.cov * Matrix.of P = 1 := by
    ext x y
    have hp := congrFun (congrFun hP x) y
    by_cases hxy : x = y
    all_goals simpa [kerMul, tsum_fintype, Matrix.mul_apply, Matrix.one_apply, kerOne, hxy]
      using hp
  exact congrArg Matrix.of.symm
    ((Matrix.inv_eq_right_inv (matrix_left hExact.cov_left)).symm.trans
      (Matrix.inv_eq_right_inv (matrix_left hJ)))

/-- Expanding the observation square leaves half the output squared norm after
subtracting the observation contribution to the Gaussian precision. -/
theorem observation_square {X Y V : Type} [Fintype X] [Fintype Y]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (Q : Y → X → ℝ) (u : X → V) (v : Y → V) :
    let m := fun Y => ∑ x, Q Y x • u x
    (∑ Y, ‖v Y - m Y‖ ^ 2 / 2) =
      (∑ x, ∑ y, kerMul (kerT Q) Q x y * inner ℝ (u x) (u y)) / 2 -
        (∑ x, ∑ Y, Q Y x * inner ℝ (u x) (v Y)) +
        (∑ Y, ‖v Y‖ ^ 2) / 2 := by
  intro m
  have hs : (∑ Y, ‖m Y‖ ^ 2) =
      ∑ x, ∑ y, kerMul (kerT Q) Q x y * inner ℝ (u x) (u y) := calc
    _ = ∑ Y, ∑ x, ∑ y, Q Y x * Q Y y * inner ℝ (u x) (u y) := by
      simp only [← real_inner_self_eq_norm_sq, m, sum_inner, inner_sum,
        real_inner_smul_left, real_inner_smul_right, mul_assoc]
      exact Finset.sum_congr rfl fun Y _ => Finset.sum_congr rfl fun x _ =>
        Finset.sum_congr rfl fun y _ => by rw [real_inner_comm (u y) (u x)]
    _ = ∑ x, ∑ y, ∑ Y, Q Y x * Q Y y * inner ℝ (u x) (u y) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := by simp only [kerMul, kerT, tsum_fintype, Finset.sum_mul]
  have hm : (∑ Y, inner ℝ (v Y) (m Y)) = ∑ x, ∑ Y, Q Y x * inner ℝ (u x) (v Y) := by
    simp only [m, inner_sum, real_inner_smul_right, real_inner_comm (v _)]
    exact Finset.sum_comm
  calc
    _ = ∑ Y, (‖v Y‖ ^ 2 / 2 - inner ℝ (v Y) (m Y) + ‖m Y‖ ^ 2 / 2) := by
      exact Finset.sum_congr rfl fun Y _ => by rw [norm_sub_sq_real]; ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div,
        ← Finset.sum_div, hs, hm]
      ring

/-- The coordinate form of the Gaussian quadratic, grouped by sites. -/
theorem ambient_quadratic {X Y : Type} [Fintype X] [Fintype Y] {n : ℕ}
    (H : X → X → ℝ) (Q : Y → X → ℝ) (u : X → Amb n) (v : Y → Amb n) :
    spinChartQuadratic (spinCovCoords n H)
      (fun i : X × Fin n => ∑ Y, Q Y i.1 * v Y i.2) (fun i => u i.1 i.2) =
        (∑ x, ∑ y, H x y * inner ℝ (u x) (u y)) / 2 -
          ∑ x, ∑ Y, Q Y x * inner ℝ (u x) (v Y) := by
  classical
  simp only [spinChartQuadratic, spinCovCoords, Fintype.sum_prod_type]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real, Finset.mul_sum]
    simp only [mul_ite, ite_mul, mul_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [mul_comm, mul_assoc]
  · refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun Y _ => ?_
    simp only [PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

/-- The kinetic and observation quadratics differ from the Gaussian quadratic
by a function of the output alone, as in L3324. -/
theorem complete_square {X Y : Type} [Fintype X] [Fintype Y] {n : ℕ}
    (K : X → X → ℝ) (Q : Y → X → ℝ) (u : X → Amb n) (v : Y → Amb n) :
    let H := fun x y => K x y + kerMul (kerT Q) Q x y
    (∑ x, ∑ y, K x y * inner ℝ (u x) (u y)) / 2 +
      (∑ Y, ‖v Y - ∑ x, Q Y x • u x‖ ^ 2 / 2) -
      spinChartQuadratic (spinCovCoords n H)
        (fun i : X × Fin n => ∑ Y, Q Y i.1 * v Y i.2) (fun i => u i.1 i.2) =
      (∑ Y, ‖v Y‖ ^ 2) / 2 := by
  intro H
  rw [ambient_quadratic, observation_square]
  simp only [H, add_mul, Finset.sum_add_distrib]
  ring

/-- Graph heights with their order-two factor removed have bounded local jets. -/
theorem height_jet (n : ℕ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {p : E} {t A : ℝ} {u : E → Amb n}, |t| ≤ 1 / 4096 → 1 ≤ A →
      ‖u p‖ ≤ 1 → LiftFlatScore.JetAt 4 u p A →
      LiftFlatScore.JetAt 4 (fun q => heightDefect t (u q)) p (24 * C * A ^ 4) := by
  let S := Metric.closedBall (0 : ℝ) (1 / 4096) ×ˢ Metric.closedBall (0 : Amb n) 1
  let F := fun q : ℝ × Amb n => heightDefect q.1 q.2
  have hS : IsCompact S := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hd (q : ℝ × Amb n) (hq : q ∈ S) : ContDiffAt ℝ 4 F q := by
    have ht : |q.1| ≤ 1 / 4096 := by simpa using hq.1
    have hu : ‖q.2‖ ≤ 1 := by simpa using hq.2
    exact contDiffAt_heightDefect contDiffAt_fst contDiffAt_snd
      (radicand_pos ht (hu.trans (by norm_num)))
  obtain ⟨C, hC, h⟩ := LiftFlatScore.JetAt.compact hS hd
  refine ⟨C, hC, ?_⟩
  intro E _ _ p t A u ht hA hu hj
  have hnorm : ‖t‖ ≤ A := ht.trans ((by norm_num : (1 / 4096 : ℝ) ≤ 1).trans hA)
  have hp : (t, u p) ∈ S := ⟨by simpa using ht, by simpa using hu⟩
  have hpair := ((LiftFlatScore.JetAt.const 4 t p).mono hnorm).pair hj
  have hfac : ((4 : ℕ).factorial : ℝ) = 24 := by norm_num [Nat.factorial]
  simpa only [Function.comp_def, F, max_self, max_eq_right hA, hfac] using hpair.comp (h _ hp)

/-- The truncated kinetic term has a four-jet error after the full kinetic
quadratic is subtracted. Only entry bounds and the zero mass are used here. -/
theorem kinetic_error_jet (n : ℕ) (A : ℝ) (hA : 1 ≤ A) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype X]
      (p : E) (e : Sph n) (u : E → X → Amb n) (q : E → Config X n)
      (b τ g S B : ℝ), 1 ≤ S → 0 ≤ B → τ ^ 2 ≤ 1 / 4096 →
      b * τ ^ 2 = S ^ 2 → b * τ ^ 4 = g ^ 2 * S ^ 4 →
      (∀ x i, ‖u x i‖ ≤ 1) → (∀ x i, inner ℝ (e : Amb n) (u x i) = 0) →
      (∀ x i, (q x i : Amb n) = graphHeight (τ ^ 2) (u x i) • (e : Amb n) + τ • u x i) →
      (∀ i, LiftFlatScore.JetAt 4 (fun x => u x i) p A) →
      ∀ (Kₜ K : X → X → ℝ), (∀ i, ∑ j, Kₜ i j = 0) →
      (∀ i j, Kₜ i j = Kₜ j i) → (∀ i j, |Kₜ i j| ≤ B) →
      (∀ i j, |Kₜ i j - K i j| ≤ B * g ^ 2) →
      LiftFlatScore.JetAt 4 (fun x => b / 2 * (∑ i, ∑ j, Kₜ i j * inner ℝ (q x i : Amb n) (q x j)) -
        S ^ 2 / 2 * (∑ i, ∑ j, K i j * inner ℝ (u x i) (u x j))) p
        ((Fintype.card X : ℝ) ^ 2 * B * C * g ^ 2 * S ^ 4) := by
  obtain ⟨D, hD, hd⟩ := height_jet n
  let G := 24 * D * A ^ 4
  let C := 1 + 16 * A ^ 2 + 16 * G ^ 2
  have hC : 1 ≤ C := by dsimp [C]; linarith [sq_nonneg A, sq_nonneg G]
  refine ⟨C, hC, ?_⟩
  intro E X _ _ _ p e u q b τ g S B hS hB ht h₂ h₄ hu htan hq hU Kₜ K hrows hsym hKₜ hK
  let d := fun x i => heightDefect (τ ^ 2) (u x i)
  have ht' : |τ ^ 2| ≤ 1 / 4096 := by simpa only [abs_of_nonneg (sq_nonneg τ)] using ht
  have hdf (i : X) : LiftFlatScore.JetAt 4 (fun x => d x i) p G :=
    hd ht' hA (hu p i) (hU i)
  have hval (x : E) :
      b / 2 * (∑ i, ∑ j, Kₜ i j * inner ℝ (q x i : Amb n) (q x j)) -
          S ^ 2 / 2 * (∑ i, ∑ j, K i j * inner ℝ (u x i) (u x j)) =
        S ^ 2 / 2 * (∑ i, ∑ j, (Kₜ i j - K i j) * inner ℝ (u x i) (u x j)) +
          (g ^ 2 * S ^ 4 / 2) * (∑ i, ∑ j, Kₜ i j * (d x i * d x j)) := by
    have H := kinetic_graph Kₜ τ e (u x) hrows hsym (htan x)
      (fun i => (radicand_pos ht' ((hu x i).trans (by norm_num))).le)
    simp only [← hq x] at H
    rw [H]
    simp only [sub_mul, Finset.sum_sub_distrib]
    dsimp [d]
    linear_combination
      h₂ * ((∑ i, ∑ j, Kₜ i j * inner ℝ (u x i) (u x j)) / 2) +
      h₄ * ((∑ i, ∑ j, Kₜ i j * (heightDefect (τ ^ 2) (u x i) *
        heightDefect (τ ^ 2) (u x j))) / 2)
  have hI (i j : X) : LiftFlatScore.JetAt 4
      (fun x => (Kₜ i j - K i j) * inner ℝ (u x i) (u x j)) p
      (B * g ^ 2 * (16 * A * A)) := by
    have H := ((hU i).inner (hU j)).smul (Kₜ i j - K i j)
    exact H.mono (by
      rw [Real.norm_eq_abs, show (2 : ℝ) ^ (4 : ℕ) = 16 by norm_num]
      exact mul_le_mul_of_nonneg_right (hK i j) (by positivity))
  have hJ (i j : X) : LiftFlatScore.JetAt 4
      (fun x => Kₜ i j * (d x i * d x j)) p (B * (16 * G * G)) := by
    have H := ((hdf i).mul (hdf j)).smul (Kₜ i j)
    exact H.mono (by
      rw [Real.norm_eq_abs, show (2 : ℝ) ^ (4 : ℕ) = 16 by norm_num]
      exact mul_le_mul_of_nonneg_right (hKₜ i j) (by positivity))
  have hs := ((LiftFlatScore.JetAt.sum Finset.univ fun i _ =>
    LiftFlatScore.JetAt.sum Finset.univ fun j _ => hI i j).smul (S ^ 2 / 2)).add
      ((LiftFlatScore.JetAt.sum Finset.univ fun i _ =>
        LiftFlatScore.JetAt.sum Finset.univ fun j _ => hJ i j).smul (g ^ 2 * S ^ 4 / 2))
  have hfun := funext hval
  rw [hfun]
  refine hs.mono ?_
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    Real.norm_of_nonneg (by positivity : 0 ≤ S ^ 2 / 2),
    Real.norm_of_nonneg (by positivity : 0 ≤ g ^ 2 * S ^ 4 / 2)]
  have hS' : S ^ 2 ≤ S ^ 4 := pow_le_pow_right₀ hS (by decide)
  have h := mul_le_mul_of_nonneg_right hS'
    (by positivity : 0 ≤ (Fintype.card X : ℝ) ^ 2 * B * g ^ 2 * (16 * A ^ 2))
  nlinarith only [h, show 0 ≤ (Fintype.card X : ℝ) ^ 2 * B * g ^ 2 * S ^ 4 by positivity,
    show 0 ≤ (Fintype.card X : ℝ) ^ 2 * B * g ^ 2 * S ^ 4 * (16 * G ^ 2) by positivity,
    show 0 ≤ (Fintype.card X : ℝ) ^ 2 * B * g ^ 2 * S ^ 4 * (16 * A ^ 2) by positivity]

private theorem kernel_entry {X : Type} {d : X → X → ℝ} {a B : ℝ} {K : X → X → ℝ}
    (h : KernelLe d a K B B) (ha : 0 ≤ a) (hd : ∀ x y, 0 ≤ d x y) (x y : X) :
    |K x y| ≤ B := by
  have hterm (z : X) : 0 ≤ Real.exp (a * d x z) * ‖K x z‖ := by positivity
  obtain ⟨hs, hb⟩ := h.1 x
  rw [← Real.norm_eq_abs]
  exact (le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (mul_nonneg ha (hd x y)))).trans
    ((hs.le_tsum y (fun z _ => hterm z)).trans hb)

/-- The folded kinetic defect, with the exponential truncation error absorbed
at the squared-noise scale. -/
theorem kinetic_fold_jet (n : ℕ) (A : ℝ) (hA : 1 ≤ A) (F : FormClass) :
    ∃ c C : ℝ, 0 < c ∧ 1 ≤ C ∧
    ∀ {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype X] [AddCommGroup X]
      (p : E) (e : Sph n) (u : E → X → Amb n) (q : E → Config X n)
      (T : Periods X) (κ : Lattice → ℝ) (b τ g S σ : ℝ), IsForm F κ → 1 ≤ σ →
      1 ≤ S → τ ^ 2 ≤ 1 / 4096 → b * τ ^ 2 = S ^ 2 → b * τ ^ 4 = g ^ 2 * S ^ 4 →
      Real.exp (-c * σ ^ 5) ≤ g ^ 2 →
      (∀ x i, ‖u x i‖ ≤ 1) → (∀ x i, inner ℝ (e : Amb n) (u x i) = 0) →
      (∀ x i, (q x i : Amb n) = graphHeight (τ ^ 2) (u x i) • (e : Amb n) + τ • u x i) →
      (∀ i, LiftFlatScore.JetAt 4 (fun x => u x i) p A) →
      let K := foldKernel T.lift T.proj (convKer κ)
      LiftFlatScore.JetAt 4 (fun x => spinActionFold T (fun o q =>
        b / 2 * ∑ z ∈ spinActionSites σ, spinActionKernel σ κ z *
          inner ℝ (q o : Amb n) (q (o + z))) (q x) -
        S ^ 2 / 2 * (∑ i, ∑ j, K i j * inner ℝ (u x i) (u x j))) p
        ((Fintype.card X : ℝ) ^ 2 * C * g ^ 2 * S ^ 4) := by
  obtain ⟨c, B, hc, hB, hspec⟩ := SpinActionKernelSpec.proof F
  obtain ⟨D, hD, hder⟩ := kinetic_error_jet n A hA
  let M := max B (2 * max F.upper 0)
  have hM : 0 ≤ M := hB.le.trans (le_max_left _ _)
  refine ⟨c, max 1 (M * D), hc, le_max_left _ _, ?_⟩
  intro E X _ _ _ _ p e u q T κ b τ g S σ hκ hσ hS ht h₂ h₄ htail hu htan hq hU K
  obtain ⟨hsym, _, hs, hbound⟩ := hspec κ hκ σ hσ
  let Kₜ := foldKernel T.lift T.proj (convKer (spinActionKernel σ κ))
  have he₁ (i j : X) : |Kₜ i j| ≤ M :=
    (kernel_entry (LiftChartBounds.cut_fold_bound T hκ σ) F.rate_pos.le
      (ObsEnergy.dist_nonneg T) i j).trans (le_max_right _ _)
  have he₂ (i j : X) : |Kₜ i j - K i j| ≤ M * g ^ 2 :=
    (kernel_entry (LiftChartBounds.cut_fold_error T hκ σ hs hbound) le_rfl
      (ObsEnergy.dist_nonneg T) i j).trans
      (mul_le_mul (le_max_left _ _) htail (Real.exp_pos _).le hM)
  have hJ := hder p e u q b τ g S M hS hM ht h₂ h₄ hu htan hq hU Kₜ K
    (LiftFlatScore.fold_actionKernel_zero_row T hκ hσ)
    (LiftChartBounds.fold_conv_symmetric T hsym) he₁ he₂
  simp only [LiftFlatScore.folded_kinetic_action T κ b σ (zero_le_one.trans hσ)]
  refine hJ.mono ?_
  calc
    _ = (Fintype.card X : ℝ) ^ 2 * (M * D) * g ^ 2 * S ^ 4 := by ring
    _ ≤ _ := by gcongr; exact le_max_right _ _

/-- Quadratic cancellation when the coordinates have been divided by the
clipping scale. -/
theorem complete_square_scaled {X Y : Type} [Fintype X] [Fintype Y] {n : ℕ}
    (K : X → X → ℝ) (Q : Y → X → ℝ) (S : ℝ) (u : X → Amb n) (v : Y → Amb n) :
    let H := fun x y => K x y + kerMul (kerT Q) Q x y
    S ^ 2 / 2 * (∑ x, ∑ y, K x y * inner ℝ (u x) (u y)) +
      S ^ 2 * (∑ Y, ‖v Y - (∑ x, Q Y x • u x)‖ ^ 2 / 2) -
      spinChartQuadratic (spinCovCoords n H)
        (fun i : X × Fin n => ∑ Y, Q Y i.1 * (S • v Y : Amb n) i.2)
        (fun i => (S • u i.1 : Amb n) i.2) =
      S ^ 2 / 2 * (∑ Y, ‖v Y‖ ^ 2) := by
  intro H
  have hi (x y : X) : K x y * inner ℝ (S • u x) (S • u y) =
      S ^ 2 * (K x y * inner ℝ (u x) (u y)) := by
    rw [real_inner_smul_left, real_inner_smul_right]
    ring
  have hm (Y : Y) : S • v Y - (∑ x, Q Y x • (S • u x)) =
      S • (v Y - ∑ x, Q Y x • u x) := by
    rw [smul_sub, Finset.smul_sum]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _
  have hq (Y : Y) : ‖S • v Y - (∑ x, Q Y x • (S • u x))‖ ^ 2 / 2 =
      S ^ 2 * (‖v Y - (∑ x, Q Y x • u x)‖ ^ 2 / 2) := by
    rw [hm, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have h := complete_square K Q (fun x => S • u x) (fun Y => S • v Y)
  simp only [hi, hq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ← Finset.mul_sum] at h
  linear_combination h

end

end SigmaModel.SpinAuxPotential
