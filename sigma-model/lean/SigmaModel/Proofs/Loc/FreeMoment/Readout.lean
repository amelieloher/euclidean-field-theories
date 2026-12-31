module

public import SigmaModel.Proofs.Loc.FreeMoment.Kernels
public import SigmaModel.Proofs.Loc.FreeMoment.Stein
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith

/-! Readout and covariance-vector estimates for `LocFreeMoment` (L3072–L3083). -/

@[expose] public section

namespace SigmaModel.LocFreeMoment

open Bg

noncomputable section

open Classical in
def readoutWeights {G : Type*} (x : G) (y : Option G) (j : G) : ℝ :=
  (if j = x then 1 else 0) - (match y with | none => 0 | some t => if j = t then 1 else 0)

theorem readoutWeights_abs {G : Type*} (x : G) (y : Option G) (j : G) :
    |readoutWeights x y j| ≤ 1 := by
  classical
  cases y with
  | none => unfold readoutWeights; split_ifs <;> norm_num
  | some y =>
    change |(if j = x then (1 : ℝ) else 0) - (if j = y then 1 else 0)| ≤ 1
    split_ifs <;> norm_num

theorem locRead_eq_sum {G : Type*} [Fintype G] (x : G) (y : Option G) (f : G → ℝ) :
    locRead x y f = ∑ j, readoutWeights x y j * f j := by
  classical
  cases y with
  | none =>
    simp [locRead, readoutWeights, ite_mul, Finset.sum_ite_eq']
  | some y =>
    simp [locRead, readoutWeights, sub_mul, Finset.sum_sub_distrib, ite_mul, Finset.sum_ite_eq']

open Classical in
def truncatedCovRow {X : TorusChain} (C : Lattice → Lattice → ℝ) (i : ℕ)
    (x : X.Grp i) (y : Option (X.Grp i)) (r : ℝ) (j : X.Grp i) : ℝ :=
  if ((X.per i).graphDist x j : ℝ) ≤ r then
    locRead x y (foldKernel (X.per i).lift (X.per i).proj C j) else 0

theorem truncatedCovRow_sum {X : TorusChain} (C : Lattice → Lattice → ℝ) (i : ℕ)
    (x : X.Grp i) (y : Option (X.Grp i)) (r : ℝ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ j, Summable (fun k => ‖C j k‖) ∧ (∑' k, ‖C j k‖) ≤ B)
    (hsym : ∀ p q, C p q = C q p)
    (hinv : ∀ γ, (X.per i).proj γ = 0 → ∀ p q, C (p + γ) (q + γ) = C p q) :
    ∑ j, |truncatedCovRow C i x y r j| ≤ 2 * B := by
  classical
  let T := X.per i
  let K := foldKernel T.lift T.proj C
  have hf (j v : X.Grp i) : K j v = K v j := by
    let f (z : Lattice) := T.lift j + T.lift v - z
    have hf₁ (z : Lattice) (hz : T.proj z = v) : T.proj (f z) = j := by
      simp [f, T.proj_lift, hz]
    have hf₂ (z : Lattice) (hz : T.proj z = j) : T.proj (f z) = v := by
      simp [f, T.proj_lift, hz, add_comm j]
    let e : {z : Lattice // T.proj z = v} ≃ {z : Lattice // T.proj z = j} :=
      ⟨fun z => ⟨f z, hf₁ z z.property⟩, fun z => ⟨f z, hf₂ z z.property⟩,
        fun z => Subtype.ext (by dsimp [f]; abel),
        fun z => Subtype.ext (by dsimp [f]; abel)⟩
    unfold K foldKernel
    rw [← e.tsum_eq (fun z => C (T.lift v) z)]
    apply tsum_congr
    intro z
    have hγ : T.proj (T.lift v - z.val) = 0 := by
      simp [T.proj_lift, z.property]
    have hh := hinv (T.lift v - z.val) hγ (T.lift j) z.val
    rw [show T.lift j + (T.lift v - z.val) = f z by dsimp [f]; abel,
      show z.val + (T.lift v - z.val) = T.lift v by abel, hsym (f z)] at hh
    exact hh.symm
  have hk (v : X.Grp i) : ∑ j, |K j v| ≤ B := by
    simp_rw [hf _ v]
    simpa only [K, Real.norm_eq_abs] using fold_row_bound C T.lift T.proj
      (x := v) (h (T.lift v)).1 (h (T.lift v)).2
  have ht (j : X.Grp i) : |truncatedCovRow C i x y r j| ≤ |locRead x y (K j)| := by
    unfold truncatedCovRow
    split_ifs <;> simp [K, T, abs_nonneg]
  refine (Finset.sum_le_sum fun j _ => ht j).trans ?_
  cases y with
  | none => simpa only [locRead] using (hk x).trans (by linarith)
  | some y =>
    simp only [locRead]
    refine (Finset.sum_le_sum fun j _ => abs_sub _ _).trans ?_
    rw [Finset.sum_add_distrib]
    linarith [hk x, hk y]

theorem scoreDirection_eq {X : TorusChain} {n : ℕ} (C : Lattice → Lattice → ℝ)
    (i : ℕ) (x : X.Grp i) (y : Option (X.Grp i)) (r : ℝ) (d : Amb n) (j : X.Grp i) :
    locScoreDirection C i x y r d j = truncatedCovRow C i x y r j • d := by
  classical
  by_cases hj : ((X.per i).graphDist x j : ℝ) ≤ r <;>
    simp [locScoreDirection, truncatedCovRow, hj]

theorem spinProj_norm_sq {n : ℕ} (e q : Sph n) :
    ‖spinProj (e : Amb n) (q : Amb n)‖ ^ 2 =
      1 - inner ℝ (e : Amb n) (q : Amb n) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, spinProj]
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, spin_norm, one_pow, norm_smul, Real.norm_eq_abs, mul_one,
    sq_abs]
  rw [real_inner_comm (q : Amb n) (e : Amb n)]
  ring

theorem chartPole_lower {n : ℕ} (e q : Sph n) (hξ : 0 < inner ℝ (e : Amb n) (q : Amb n))
    {b R : ℝ} (hb : 0 < b)
    (hz : ‖Real.sqrt b • spinProj (e : Amb n) (q : Amb n)‖ ≤ R)
    (hRb : R ^ 2 ≤ b / 4) :
    3 / 4 < inner ℝ (e : Amb n) (q : Amb n) := by
  have hh := pow_le_pow_left₀ (norm_nonneg _) hz 2
  rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hb.le,
    spinProj_norm_sq] at hh
  have hy : 1 - inner ℝ (e : Amb n) (q : Amb n) ^ 2 ≤ 1 / 4 :=
    (le_div_iff₀' hb).2 (hh.trans hRb) |>.trans_eq (by field_simp)
  by_contra! hbad
  have ht := pow_le_pow_left₀ hξ.le hbad 2
  nlinarith

theorem spinProj_norm_le_one {n : ℕ} (e q : Sph n) : ‖spinProj (e : Amb n) (q : Amb n)‖ ≤ 1 :=
  (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [spinProj_norm_sq]; nlinarith)

theorem residualReadout_eq {X : TorusChain} {n : ℕ} (g : ℕ → StepGrid) (b : ℕ → ℝ)
    (C : Lattice → Lattice → ℝ) (i : ℕ) (x : X.Grp i) (y : Option (X.Grp i))
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n) (d : Amb n)
    (hd : inner ℝ
      (V ((X.per i).blockOf (g i) (X.per (i + 1)) x) : Amb n) d = 0) :
    let e := V ((X.per i).blockOf (g i) (X.per (i + 1)) x)
    let P := foldKernel (X.per i).lift (X.per (i + 1)).proj ((g i).pred C)
    let m := -inner ℝ d (locRead x y (fun a =>
      ∑ Y, P a Y • (Real.sqrt (b (i + 1)) • spinProj (e : Amb n) (V Y))))
    inner ℝ d (locFreeResidual (X := X) g b C i x y q V) =
      residualReadout (Real.sqrt (b i)) (readoutWeights x y) d m q := by
  intro e P m
  have hde : inner ℝ d (e : Amb n) = 0 := (real_inner_comm _ _).trans hd
  have hf (a : X.Grp i) :
      inner ℝ d (Real.sqrt (b i) • spinProj (e : Amb n) (q a : Amb n)) =
        Real.sqrt (b i) * inner ℝ d (q a : Amb n) := by
    simp [spinProj, inner_sub_right, real_inner_smul_right, hde]
  unfold residualReadout
  rw [← locRead_eq_sum]
  change inner ℝ d (locRead x y (fun a =>
    Real.sqrt (b i) • spinProj (e : Amb n) (q a) -
      ∑ Y, P a Y • (Real.sqrt (b (i + 1)) • spinProj (e : Amb n) (V Y)))) = _
  cases y <;> simp only [m, locRead, inner_sub_right, hf] <;> ring

theorem residual_abs_bound {X : TorusChain} {n : ℕ} (g : ℕ → StepGrid) (b : ℕ → ℝ)
    (C : Lattice → Lattice → ℝ) (i : ℕ) (x : X.Grp i) (y : Option (X.Grp i))
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n) (d : Amb n)
    (hd : ‖d‖ ≤ 1) {B : ℝ} (hB : 0 ≤ B)
    (hP : ∀ j, Summable (fun k => ‖(g i).pred C j k‖) ∧ (∑' k, ‖(g i).pred C j k‖) ≤ B)
    (hb : 1 ≤ b i) (hb' : b (i + 1) ≤ 4 * b i) :
    |inner ℝ d (locFreeResidual (X := X) g b C i x y q V)| ≤ (2 + 4 * B) * b i := by
  let e := V ((X.per i).blockOf (g i) (X.per (i + 1)) x)
  let P := foldKernel (X.per i).lift (X.per (i + 1)).proj ((g i).pred C)
  let w (Y : X.Grp (i + 1)) := Real.sqrt (b (i + 1)) • spinProj (e : Amb n) (V Y)
  let z (j : X.Grp i) := Real.sqrt (b i) • spinProj (e : Amb n) (q j)
  have hbt : Real.sqrt (b i) ≤ b i := by
    calc
      _ ≤ Real.sqrt (b i ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = _ := Real.sqrt_sq (by linarith)
  have hbt' : Real.sqrt (b (i + 1)) ≤ 2 * b i := by
    refine (Real.sqrt_le_sqrt hb').trans ?_
    rw [Real.sqrt_mul (by norm_num : 0 ≤ (4 : ℝ)), show Real.sqrt 4 = 2 by
      simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num] using
        Real.sqrt_sq (show 0 ≤ (2 : ℝ) by norm_num)]
    linarith
  have hw (Y : X.Grp (i + 1)) : ‖w Y‖ ≤ 2 * b i := by
    rw [show ‖w Y‖ = Real.sqrt (b (i + 1)) * ‖spinProj (e : Amb n) (V Y)‖ by
      simp [w, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]]
    exact (mul_le_of_le_one_right (Real.sqrt_nonneg _) (spinProj_norm_le_one e (V Y))).trans hbt'
  have hz (j : X.Grp i) : ‖z j‖ ≤ b i := by
    rw [show ‖z j‖ = Real.sqrt (b i) * ‖spinProj (e : Amb n) (q j)‖ by
      simp [z, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]]
    exact (mul_le_of_le_one_right (Real.sqrt_nonneg _) (spinProj_norm_le_one e (q j))).trans hbt
  have hp (j : X.Grp i) : ∑ Y, ‖P j Y‖ ≤ B :=
    fold_row_bound _ _ _ j (hP ((X.per i).lift j)).1 (hP ((X.per i).lift j)).2
  have hj (j : X.Grp i) : ‖z j - ∑ Y, P j Y • w Y‖ ≤ (1 + 2 * B) * b i := by
    have hs : ‖∑ Y, P j Y • w Y‖ ≤ B * (2 * b i) := by
      refine (norm_sum_le _ _).trans ?_
      simp only [norm_smul]
      exact (Finset.sum_le_sum fun Y _ =>
        mul_le_mul_of_nonneg_left (hw Y) (norm_nonneg _)).trans
        (by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (hp j) (by linarith))
    exact (norm_sub_le _ _).trans (by linarith [hz j])
  refine (abs_real_inner_le_norm _ _).trans ((mul_le_of_le_one_left
    (norm_nonneg _) hd).trans ?_)
  change ‖locRead x y (fun j => z j - ∑ Y, P j Y • w Y)‖ ≤ _
  cases y with
  | none => exact (hj x).trans (by nlinarith)
  | some y =>
    refine (norm_sub_le _ _).trans ?_
    linarith [hj x, hj y]

end

end SigmaModel.LocFreeMoment
