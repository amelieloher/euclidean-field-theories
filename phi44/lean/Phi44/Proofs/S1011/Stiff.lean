module

public import Phi44.Statements.S1011.Covariance
public import Phi44.Statements.S9.CriticalFlow
public import Phi44.Statements.Foundations.Fnd.Inequalities
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Identification of the limiting stiffness

The annular covariance estimate and the free Green function asymptotic
identify the limit in Proposition 9.5 (line 2921) with the stiffness in
Theorem A (lines 123–126 and 3239–3249).
-/

open Filter
open scoped Topology

namespace Phi44.Proofs

private theorem abs_coord_le_siteNorm (x : Site) (i : Fin 4) :
    |(x i : ℝ)| ≤ siteNorm x := by
  have hs : 0 ≤ ∑ j : Fin 4, (x j : ℝ) ^ 2 :=
    Finset.sum_nonneg fun j _ => sq_nonneg (x j : ℝ)
  have hi : (x i : ℝ) ^ 2 ≤ ∑ j : Fin 4, (x j : ℝ) ^ 2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg (x j : ℝ)) (Finset.mem_univ i)
  unfold siteNorm
  apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
  rwa [sq_abs, Real.sq_sqrt hs]

private theorem one_le_siteNorm_of_ne_zero {x : Site} (hx : x ≠ 0) : 1 ≤ siteNorm x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  have hi' : x i ≠ 0 := hi
  have hInt : (1 : ℤ) ≤ |x i| := by
    have := abs_pos.mpr hi'
    omega
  have hReal : (1 : ℝ) ≤ |(x i : ℝ)| := by exact_mod_cast hInt
  exact hReal.trans (abs_coord_le_siteNorm x i)

private theorem siteNorm_tendsto_cofinite : Tendsto siteNorm cofinite atTop := by
  refine tendsto_atTop.2 fun R => eventually_cofinite.2 ?_
  let B : ℤ := ⌈R⌉
  have hBox : (Set.pi Set.univ (fun _ : Fin 4 => Set.Icc (-B) B)).Finite :=
    Set.Finite.pi fun _ => Set.finite_Icc _ _
  refine hBox.subset fun x hx i _ => ?_
  have hi : |(x i : ℝ)| ≤ (B : ℝ) :=
    (abs_coord_le_siteNorm x i).trans ((lt_of_not_ge hx).le.trans (Int.le_ceil R))
  have hl : (-B : ℤ) ≤ x i := by exact_mod_cast (abs_le.mp hi).1
  have hu : x i ≤ B := by exact_mod_cast (abs_le.mp hi).2
  exact ⟨hl, hu⟩

private theorem exists_cofinite_annulus (D : TunedSetup) (hb : 1 < D.b) :
    ∃ m : Site → ℕ, Tendsto m cofinite atTop ∧
      ∀ x : Site, x ≠ 0 → D.ell (m x) ≤ siteNorm x ∧ siteNorm x < D.ell (m x + 1) := by
  classical
  have hb' : (1 : ℝ) < D.b := by exact_mod_cast hb
  have hmono : Monotone D.ell := fun _ _ h => pow_le_pow_right₀ hb'.le h
  have hell : Tendsto D.ell atTop atTop := tendsto_pow_atTop_atTop_of_one_lt hb'
  have hex (x : Site) : ∃ n : ℕ, siteNorm x < D.ell (n + 1) := by
    obtain ⟨n, hn⟩ := (hell.eventually_gt_atTop (siteNorm x)).exists
    exact ⟨n, hn.trans_le (hmono (Nat.le_succ n))⟩
  let m (x : Site) := Nat.find (hex x)
  have hup (x : Site) : siteNorm x < D.ell (m x + 1) := Nat.find_spec (hex x)
  refine ⟨m, tendsto_atTop.2 fun N => ?_, fun x hx => ⟨?_, hup x⟩⟩
  · filter_upwards [tendsto_atTop.1 siteNorm_tendsto_cofinite (D.ell N)] with x hx
    by_contra! h
    exact (not_lt_of_ge hx) ((hup x).trans_le (hmono (Nat.succ_le_of_lt h)))
  · cases hm : m x with
    | zero =>
      simpa only [TunedSetup.ell, pow_zero] using one_le_siteNorm_of_ne_zero hx
    | succ n =>
      have hn : n < Nat.find (hex x) := by
        change n < m x
        rw [hm]
        exact Nat.lt_succ_self n
      exact le_of_not_gt (Nat.find_min (hex x) hn)

private theorem tendsto_of_abs_sub_le {f u bound : Site → ℝ} {a : ℝ}
    (hu : Tendsto u cofinite (𝓝 a)) (hb : Tendsto bound cofinite (𝓝 0))
    (h : ∀ᶠ x in cofinite, |f x - u x| ≤ bound x) : Tendsto f cofinite (𝓝 a) := by
  apply hu.congr_dist
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
    (Eventually.of_forall fun x => dist_nonneg (x := u x) (y := f x)) ?_
  filter_upwards [h] with x hx
  rwa [dist_comm, Real.dist_eq]

private theorem scaled_green_tendsto (h : LatticeGreen.asymptotics.Stmt) :
    Tendsto (fun x : Site => 4 * Real.pi ^ 2 * siteNorm x ^ 2 * latticeGreen x)
      cofinite (𝓝 1) := by
  obtain ⟨C, hC⟩ := h
  let K : ℝ := 4 * Real.pi ^ 2
  have hK : 0 < K := by dsimp only [K]; positivity
  have hInv : Tendsto (fun x : Site => (siteNorm x)⁻¹) cofinite (𝓝 0) :=
    tendsto_inv_atTop_zero.comp siteNorm_tendsto_cofinite
  have hBound : Tendsto (fun x : Site => (K * C) * (siteNorm x)⁻¹ ^ 2)
      cofinite (𝓝 0) := by
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] using
      (hInv.pow 2).const_mul (K * C)
  refine tendsto_of_abs_sub_le tendsto_const_nhds hBound ?_
  filter_upwards [eventually_cofinite_ne (0 : Site)] with x hx
  let s := siteNorm x
  have hs : 0 < s := lt_of_lt_of_le zero_lt_one (one_le_siteNorm_of_ne_zero hx)
  change |K * s ^ 2 * latticeGreen x - 1| ≤ K * C * s⁻¹ ^ 2
  calc
    _ = |K * s ^ 2 * (latticeGreen x - (K * s ^ 2)⁻¹)| := by
      rw [mul_sub, mul_inv_cancel₀ (mul_ne_zero hK.ne' (pow_ne_zero _ hs.ne'))]
    _ = K * s ^ 2 * |latticeGreen x - (K * s ^ 2)⁻¹| := by
      rw [abs_mul, abs_of_pos (mul_pos hK (pow_pos hs 2))]
    _ ≤ K * s ^ 2 * (C / s ^ 4) :=
      mul_le_mul_of_nonneg_left (hC x hx) (mul_nonneg hK.le (sq_nonneg _))
    _ = _ := by
      field_simp [hs.ne']

private theorem identify_flow_stiffness {D : TunedSetup} {g C nuInf : ℝ}
    (T : TunedFlow D g) {m : Site → ℕ} (hm : Tendsto m cofinite atTop)
    (hann : ∀ x : Site, x ≠ 0 → D.ell (m x) ≤ siteNorm x ∧ siteNorm x < D.ell (m x + 1))
    (hcov : ∀ (j : ℕ) (x : Site), D.ell j ≤ siteNorm x → siteNorm x < D.ell (j + 1) →
      |twoPoint g x - latticeGreen x / T.critNu j| ≤ C * T.critG j ^ 2 / siteNorm x ^ 2)
    (hGreen : Tendsto (fun x : Site => 4 * Real.pi ^ 2 * siteNorm x ^ 2 * latticeGreen x)
      cofinite (𝓝 1))
    (hNu : Tendsto T.critNu atTop (𝓝 nuInf)) (hNuPos : 0 < nuInf)
    (hG : Summable (fun j => T.critG j ^ 2)) :
    StiffnessDefined g ∧ Tendsto T.critNu atTop (𝓝 (stiffness g)) := by
  let K : ℝ := 4 * Real.pi ^ 2
  have hK : 0 < K := by dsimp only [K]; positivity
  have hMain : Tendsto (fun x : Site => K * siteNorm x ^ 2 * latticeGreen x / T.critNu (m x))
      cofinite (𝓝 nuInf⁻¹) := by
    have h := hGreen.div (hNu.comp hm) hNuPos.ne'
    change Tendsto (fun x : Site => K * siteNorm x ^ 2 * latticeGreen x / T.critNu (m x))
      cofinite (𝓝 (1 / nuInf)) at h
    simpa only [one_div] using h
  have hErr : Tendsto (fun x : Site => K * C * T.critG (m x) ^ 2) cofinite (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using
      (hG.tendsto_atTop_zero.comp hm).const_mul (K * C)
  have hScaled : Tendsto (fun x : Site => K * siteNorm x ^ 2 * twoPoint g x)
      cofinite (𝓝 nuInf⁻¹) := by
    refine tendsto_of_abs_sub_le hMain hErr ?_
    filter_upwards [eventually_cofinite_ne (0 : Site)] with x hx
    let s := siteNorm x
    have hs : 0 < s := lt_of_lt_of_le zero_lt_one (one_le_siteNorm_of_ne_zero hx)
    have hKs : 0 ≤ K * s ^ 2 := mul_nonneg hK.le (sq_nonneg _)
    calc
      _ = |K * s ^ 2 * (twoPoint g x - latticeGreen x / T.critNu (m x))| := by
        rw [mul_sub, mul_div_assoc]
      _ = K * s ^ 2 * |twoPoint g x - latticeGreen x / T.critNu (m x)| := by
        rw [abs_mul, abs_of_nonneg hKs]
      _ ≤ K * s ^ 2 * (C * T.critG (m x) ^ 2 / s ^ 2) :=
        mul_le_mul_of_nonneg_left (hcov (m x) x (hann x hx).1 (hann x hx).2) hKs
      _ = _ := by
        field_simp [hs.ne']
  have hInv : Tendsto (fun x : Site => (K * siteNorm x ^ 2 * twoPoint g x)⁻¹)
      cofinite (𝓝 nuInf) := by
    simpa only [inv_inv] using hScaled.inv₀ (inv_ne_zero hNuPos.ne')
  have heq : stiffness g = nuInf := stiffness_eq_of_tendsto hInv
  rw [StiffnessDefined, heq]
  exact ⟨⟨hNuPos, hInv⟩, hNu⟩

/-- The critical flow has the stiffness of Theorem A (paper lines 3239–3249). -/
public theorem flowStiffnessEq_of (h1 : Phi44.CriticalCovariance.Stmt)
    (h2 : Phi44.CriticalFlow.Stmt) (h3 : Phi44.LatticeGreen.asymptotics.Stmt)
    (h4 : Phi44.TunedFlowExists.Stmt) : Phi44.FlowStiffnessEq.Stmt := by
  have hGreen := scaled_green_tendsto h3
  unfold CriticalCovariance.Stmt TunedSetup.Eventually at h1
  unfold CriticalFlow.Stmt TunedSetup.Eventually at h2
  unfold TunedFlowExists.Stmt TunedSetup.Eventually at h4
  unfold FlowStiffnessEq.Stmt TunedSetup.Eventually
  filter_upwards [h1, h2, h4] with kap h1 h2 h4
  filter_upwards [h1, h2, h4, eventually_ge_atTop (2 : ℕ)] with b h1 h2 h4 hb
  intro bpos hodd
  filter_upwards [h1 bpos hodd, h2 bpos hodd, h4 bpos hodd] with θ h1 h2 h4
  intro Q Qpos hQ
  filter_upwards [h1 Q Qpos hQ, h2 Q Qpos hQ, h4 Q Qpos hQ] with Cbar h1 h2 h4
  filter_upwards [h1, h2, h4] with K' h1 h2 h4
  obtain ⟨C, _, h1⟩ := h1
  obtain ⟨_, _, _, _, h2⟩ := h2
  let D : TunedSetup := ⟨kap, b, θ, Q, Cbar, K', bpos, Qpos⟩
  obtain ⟨m, hm, hann⟩ := exists_cofinite_annulus D hb
  filter_upwards [h1, h2, h4] with g hcov hflow hex
  have hT (T : TunedFlow D g) :
      StiffnessDefined g ∧ Tendsto T.critNu atTop (𝓝 (stiffness g)) := by
    obtain ⟨_, _, hSize, _, _, hG, _, nuInf, hNu, _, _⟩ := hflow.2 T
    have hLower : (3 / 4 : ℝ) ≤ nuInf :=
      ge_of_tendsto' hNu fun j => by
        have h := (abs_le.mp (hSize j).2.2).1
        linarith only [h]
    exact identify_flow_stiffness T hm hann (hcov.2 T).2 hGreen hNu
      (lt_of_lt_of_le (by norm_num) hLower) hG
  obtain ⟨T⟩ := hex
  exact ⟨hcov.1, (hT T).1, fun T' => (hT T').2⟩

end Phi44.Proofs
