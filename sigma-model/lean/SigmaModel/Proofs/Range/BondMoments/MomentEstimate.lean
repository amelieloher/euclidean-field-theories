module

public import SigmaModel.Statements.Range.Bonds
public import SigmaModel.Statements.Excess.Rectangle
public import SigmaModel.Proofs.Model.Literal.GridRemaining
public import SigmaModel.Proofs.Loc.RectanglePressure.Pressure

/-! RelaxBondMoments, P2:L6381–6384, from L6243–6269 at the microscopic level. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel
namespace RelaxBondMoments

private theorem depth {L : ℕ} (hL : 2 ≤ L) (m : ℕ) (hm : 1 ≤ m) :
    ∃ k : ℕ, 1 ≤ k ∧ m ≤ 4 * L^k ∧
      1 + (k : ℝ) ≤ (3 / Real.log 3 + 1 / Real.log L) * Real.log (2 + m) := by
  have hlogL : 0 < Real.log (L : ℝ) := Real.log_pos (by exact_mod_cast hL)
  have hlogm : 0 < Real.log (2 + (m : ℝ)) :=
    Real.log_pos (by exact_mod_cast (show 1 < 2 + m by omega))
  let t := Real.log (2 + (m : ℝ)) / Real.log L
  have ht : 0 ≤ t := by dsimp [t]; positivity
  let k := ⌈t⌉₊ + 1
  have hk : t ≤ (k : ℝ) := (Nat.le_ceil t).trans (by simp [k])
  have hpow : (2 + (m : ℝ)) ≤ (L : ℝ)^k := by
    apply (Real.strictMonoOn_log.le_iff_le
      (Set.mem_Ioi.mpr (show 0 < 2 + (m : ℝ) by positivity))
      (Set.mem_Ioi.mpr (pow_pos (show 0 < (L : ℝ) by exact_mod_cast (show 0 < L by omega)) k))).mp
    rw [Real.log_pow]
    exact (div_le_iff₀ hlogL).mp hk
  have hpow' : m ≤ L^k := by
    exact_mod_cast (show (m : ℝ) ≤ (L : ℝ)^k by linarith)
  refine ⟨k, by dsimp [k]; omega, by omega, ?_⟩
  have hk' := Nat.ceil_lt_add_one ht
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlog3m : Real.log 3 ≤ Real.log (2 + (m : ℝ)) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast (show 3 ≤ 2 + m by omega))
  have hthree : 3 ≤ 3 / Real.log 3 * Real.log (2 + (m : ℝ)) := by
    calc
      3 = 3 / Real.log 3 * Real.log 3 := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hlog3m (by positivity)
  simp only [k, Nat.cast_add, Nat.cast_one]
  rw [add_mul]
  dsimp [t] at hk'
  linarith [show 1 / Real.log (L : ℝ) * Real.log (2 + (m : ℝ)) =
    Real.log (2 + (m : ℝ)) / Real.log L by ring]

private theorem singleton_mean {R n : ℕ} (q : Config (Site R R) n) (x : Site R R) :
    meanDir q (square x 1) = (q x : Amb n) := by
  have hs : square x 1 = {x} := by simp [square]
  simp [hs, meanDir]

private theorem grid_zero {n L : ℕ} (hn : 3 ≤ n) (hL : 2 ≤ L)
    {H β : ℝ} (hH : 2 ≤ H) (hβ : H ≤ β) :
    ∃ B : ℕ → ℝ, MassGridData n L H β B 0 ∧ B 0 = β := by
  have hbase : (2 * Real.pi)⁻¹ ≤ H :=
    (inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])).trans (by linarith)
  have hex (i : ℕ) : ∃ B : ℝ, i ≤ gridTop n L H β →
      IsRemaining n β ((L : ℝ)^i) B := by
    by_cases hi : i ≤ gridTop n L H β
    · obtain ⟨B, hB, _⟩ := GridRemaining.proof n hn L hL H β hbase hβ i hi
      exact ⟨B, fun _ => hB⟩
    · exact ⟨0, fun h => (hi h).elim⟩
  choose B hB using hex
  refine ⟨B, ⟨hβ, Nat.zero_le _, hB⟩, ?_⟩
  apply isRemaining_unique hn (hB 0 (Nat.zero_le _))
  exact ⟨by simp, hbase.trans hβ, hbase.trans hβ, by simp⟩

private theorem rescale {R n p : ℕ} [NeZero R] {β C : ℝ} {k : ℕ}
    (hβ : 0 < β) (x y : Site R R)
    (h : eLpNorm (fun q : Config (Site R R) n => (q x : Amb n) - (q y : Amb n))
      (p : ℝ≥0∞) (torusLaw β R R n) ≤
        ENNReal.ofReal (C * √((1 + (k : ℝ)) / β))) :
    eLpNorm (fun q : Config (Site R R) n => √β • ((q x : Amb n) - (q y : Amb n)))
      (p : ℝ≥0∞) (torusLaw β R R n) ≤ ENNReal.ofReal (C * √(1 + (k : ℝ))) := by
  rw [show (fun q : Config (Site R R) n => √β • ((q x : Amb n) - (q y : Amb n))) =
    √β • (fun q => (q x : Amb n) - (q y : Amb n)) from rfl, eLpNorm_const_smul]
  rw [Real.enorm_eq_ofReal (Real.sqrt_nonneg _)]
  refine (show ENNReal.ofReal (√β) * _ ≤ ENNReal.ofReal (√β) *
      ENNReal.ofReal (C * √((1 + (k : ℝ)) / β)) by gcongr).trans ?_
  rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), Real.sqrt_div (by positivity : 0 ≤ 1+(k:ℝ))]
  have hs : √β ≠ 0 := (Real.sqrt_pos.2 hβ).ne'
  apply ENNReal.ofReal_le_ofReal
  field_simp
  exact le_rfl

end RelaxBondMoments

open RelaxBondMoments in
theorem RelaxBondMoments.from_mean_chord (hmass : MassLocalMeanChord.Stmt)
    (hwindow : CountWindow.Stmt) : RelaxBondMoments.Stmt := by
  intro n hn a ha p hp
  obtain ⟨K, bW, hK, hbW, win⟩ := hwindow n hn a ha
  obtain ⟨L₀, hL₀, mean⟩ := hmass n hn
  let L := 2^L₀
  have hpow (j : ℕ) : j ≤ 2^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ]
      have : 0 < (2 : ℕ)^j := by positivity
      omega
  have hL : L₀ ≤ L := hpow L₀
  have hL2 := hL₀.trans hL
  obtain ⟨H, hH, mean⟩ := mean L hL ⟨L₀, rfl⟩
  obtain ⟨C, hC, mean⟩ := mean H le_rfl 1 le_rfl a K ha hK.le p (by exact_mod_cast hp)
  let A := 3 / Real.log 3 + 1 / Real.log L
  have hA : 0 < A := by
    dsimp [A]
    have : 0 < Real.log (L : ℝ) := Real.log_pos (by exact_mod_cast hL2)
    have : 0 < Real.log 3 := Real.log_pos (by norm_num)
    positivity
  refine ⟨C * √A, by positivity, ?_⟩
  intro m hm
  obtain ⟨k, hk, hmk, hklog⟩ := depth hL2 m hm
  obtain ⟨B₀, hB₀, mean⟩ := mean k hk
  refine ⟨max H (max B₀ bW), by linarith [le_max_left H (max B₀ bW)], ?_⟩
  intro β hβ R _ hR haR x i
  have hβH := (le_max_left _ _).trans hβ
  have hβpos : 0 < β := by linarith
  obtain ⟨B, hg, hB⟩ := grid_zero hn hL2 hH hβH
  obtain ⟨pressure, hp'⟩ := LocPressureExists.proof n hn β hβpos
  have hside : MassAdmittedSide n L 1 H a K β R :=
    ⟨hR, haR, Or.inr ⟨pressure, hp', fun t w _ _ _ _ =>
      (win β pressure ((le_max_right B₀ bW).trans ((le_max_right H _).trans hβ))
        hp' R haR).2 t w⟩⟩
  have hBlarge : B₀ ≤ B 0 := by
    rw [hB]
    exact (le_max_left B₀ bW).trans ((le_max_right H _).trans hβ)
  have h := mean β B 0 R hg hBlarge hside x k le_rfl
  have hmom : eLpNorm (fun q : Config (Site R R) n =>
      (q x : Amb n) - (q (x + m • step R R i) : Amb n))
      (p : ℝ≥0∞) (torusLaw β R R n) ≤ ENNReal.ofReal (C * √((1 + (k : ℝ)) / β)) := by
    fin_cases i
    · have h' := h (m : ℤ) 0 (by simpa using hmk)
      simpa [hB, singleton_mean, step, nsmul_eq_mul] using h'
    · have h' := h 0 (m : ℤ) (by simpa using hmk)
      simpa [hB, singleton_mean, step, nsmul_eq_mul] using h'
  refine (rescale hβpos _ _ hmom).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [mul_assoc, ← Real.sqrt_mul hA.le]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hklog) hC.le

end SigmaModel
