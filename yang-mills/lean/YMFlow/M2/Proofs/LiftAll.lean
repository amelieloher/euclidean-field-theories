module

public import YMFlow.M2.Statements.Linear
public import YMFlow.M2.Proofs.LiftAll.Limit
public import YMFlow.M2.Proofs.LiftAll.Jconv
public import YMFlow.M2.Proofs.LiftAll.Dom
public import YMFlow.M2.Proofs.LiftAll.Conv
import YMFlow.Lib.Misc.Misc01
import YMFlow.Lib.Misc.Misc13
import YMFlow.Lib.Misc.Misc30
import YMFlow.Lib.Torus.Torus06

/-!
# Lemma l.lift (Lemma 6.7) for `m ∈ {0,1,…,∞}`

The constants are those of M1 `Lift` (finite `m`), whose body is `BodyOf` for `K_m, K_{m+j}, J_{m,j}`.
For `K_∞` the body is the limit `m → ∞` of the finite bodies (`LiftAll/Limit`), with:
* `J_n → J_∞` entrywise by Statement 4.9(v) and the rate `‖K_n - K_∞‖_ν ≤ C b^{-n}` of l.km, then
  `J_{m,j} → J_∞^j` (`LiftAll/Jconv`);
* the right side of (e.longlift) bounded uniformly in `m` on `[-π,π]⁴ \ {0}` (`LiftAll/Dom`, from l.km (i),
  (ii)) and convergent there (`LiftAll/Conv`, from the rates of l.km for `Ĝ_m` and `K_m`).
Statement 4.5 (`Symbols`) is not used.
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.LiftAll

open YMFlow Filter Topology

private theorem mnorm_pXp_le (k : Dir → ℝ) (X : Matrix Dir Dir ℂ) :
    mnorm (piK k * X * piK k) ≤ 64 * mnorm X := by
  have hP := Lib.Misc.mnorm_piK_le k
  have hP0 := Lib.Torus.mnorm_nonneg (piK k)
  have hX0 := Lib.Torus.mnorm_nonneg X
  calc mnorm (piK k * X * piK k) ≤ 4 * mnorm (piK k * X) * mnorm (piK k) := Lib.Misc.mnorm_mul _ _
    _ ≤ 4 * (4 * mnorm (piK k) * mnorm X) * mnorm (piK k) := by gcongr; exact Lib.Misc.mnorm_mul _ _
    _ = 16 * (mnorm (piK k) * mnorm (piK k)) * mnorm X := by ring
    _ ≤ 16 * (2 * 2) * mnorm X := by gcongr
    _ = 64 * mnorm X := by ring

/-- The `m = ∞` case. -/
private theorem inf_body {N : ℕ} {ε : ℝ} (K : Construction N ε) (hKm : M2.KmAll.Stmt N ε K)
    (hFl : Fluctuation.Stmt N ε K) {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hL : ∀ m j, Lift.Body K.params c C m j) (j : ℕ) (Kinf : Kern) (hKinf : IsKinf K.params Kinf) :
    M2.LiftAll.BodyOf K.params c C Kinf Kinf (Jinfj K.params Kinf j) j := by
  obtain ⟨-, -, c₀, ν, C₀, hc₀, hc₀1, hν, hC₀, hBody, -, ⟨G, hG⟩, hInf⟩ := hKm
  obtain ⟨hIB, -, hIr⟩ := hInf Kinf G hKinf hG
  obtain ⟨c', C', hc', hFB⟩ := hFl c₀ ν hc₀ hc₀1 hν
  have hB := fun m => (hBody m 0).1
  have hb3 : (3 : ℝ) ≤ (K.params.b : ℝ) := by exact_mod_cast K.three_le_b
  have hbi0 : (0 : ℝ) ≤ (K.params.b : ℝ)⁻¹ := by positivity
  have hbi1 : (K.params.b : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hr : Tendsto (fun n => ((K.params.b : ℝ)⁻¹) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hbi0 hbi1
  -- `J_n → J_∞`
  have hJb : ∀ n (g f : Link ℤ), |Jseq K.params n g f| ≤
      C' * Real.exp (-(c' * (pdist g.1 (coarseZ K.params.b f.1) : ℝ))) :=
    fun n => (hFB _ (hB n).2.1).1.2.2.2.2.1
  have hC'0 : 0 ≤ C' := by
    have h := hJb 0 (0, 0) (0, 0)
    have := Real.exp_pos (-(c' * (pdist ((0, 0) : Link ℤ).1
      (coarseZ K.params.b ((0, 0) : Link ℤ).1) : ℝ)))
    nlinarith [abs_nonneg (Jseq K.params 0 (0, 0) (0, 0))]
  have hJconv : ∀ e f, Tendsto (fun n => Jseq K.params n e f) atTop (𝓝 (Jinf K.params Kinf e f)) := by
    intro e f
    refine tendsto_of_rate (a := C' * C₀) hr fun n => ?_
    have h6 := ((hFB _ (hB n).2.1).2.2.2.2.1 Kinf hIB.2.1).2.1 e f
    have h7 := (hIr n).1
    set x := Real.exp (-(c' * (pdist e.1 (coarseZ K.params.b f.1) : ℝ)))
    have hx0 : 0 ≤ x := (Real.exp_pos _).le
    have hx1 : x ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
    have hβ : 0 ≤ C₀ * ((K.params.b : ℝ)⁻¹) ^ n := by positivity
    have h8 : ENNReal.ofReal |Jseq K.params n e f - Jinf K.params Kinf e f| ≤
        ENNReal.ofReal (C' * x * (C₀ * ((K.params.b : ℝ)⁻¹) ^ n)) := by
      rw [ENNReal.ofReal_mul (by positivity)]
      exact h6.trans (mul_le_mul_right h7 _)
    rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h8
    refine h8.trans ?_
    have : C' * x ≤ C' := mul_le_of_le_one_right hC'0 hx1
    nlinarith
  have hM : ∀ j, ∃ D, 0 ≤ D ∧ ∀ m e g, |Jmulti K.params m j e g| ≤ D := fun j =>
    ⟨C ^ j, by positivity, fun m e g => ((hL m j).2 e g).trans
      (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))))⟩
  have hJm := jmulti_tendsto K.params Kinf hc' hJconv hJb hM j
  -- the right side of (e.longlift): uniform bound and convergence
  refine body_lim K.params Kinf j (fun m => hL m j) hJm (fun B => ?_) (fun B k hk h0 => ?_)
  · obtain ⟨M, hM⟩ := longlift_dom K.params j B hC₀.le
    refine ⟨M, fun m k hk h0 i => hM _ _ k hk h0 ?_ ((hB (m + j)).2.2.2.1 _).2.2 i⟩
    have h1 := (hB m).1 k (Lib.Misc.hsq_pos hk h0).ne'
    exact ⟨_, h1.1, h1.2.2.2⟩
  · have hk' := (Lib.Misc.hsq_pos hk h0).ne'
    refine longlift_tendsto K.params j (⇑B) k ?_ ?_
    · refine tendsto_of_mnorm (r := fun m => 64 * (C₀ * (((K.params.b : ℝ)⁻¹) ^ 2) ^ m)) ?_ fun m => ?_
      · have := tendsto_pow_atTop_nhds_zero_of_lt_one (r := ((K.params.b : ℝ)⁻¹) ^ 2)
          (by positivity) (by nlinarith)
        simpa using (this.const_mul C₀).const_mul 64
      · rw [((hB m).1 k hk').1, (hIB.1 k hk').1, ← Matrix.sub_mul, ← Matrix.mul_sub]
        refine (mnorm_pXp_le k _).trans ?_
        have h : mnorm (G k - Ghat K.b K.r m (realK k)) ≤ C₀ * (((K.params.b : ℝ)⁻¹) ^ 2) ^ m := by
          rw [← pow_mul]; exact (hIr m).2 k hk'
        have e : mnorm (Ghat K.b K.r m (realK k) - G k) = mnorm (G k - Ghat K.b K.r m (realK k)) :=
          norm_sub_rev (fun i j => Ghat K.b K.r m (realK k) i j) (fun i j => G k i j)
        rw [e]
        exact mul_le_mul_of_nonneg_left h (by norm_num)
    · refine tendsto_of_mnorm (r := fun m => C₀ * ((K.params.b : ℝ)⁻¹) ^ (m + j)) ?_ fun m =>
        mnorm_symbolK_sub_le (hB (m + j)).2.2.2.2.2.2.2.1 hIB.2.2.2.2.2.2.2.1 hν.le
          (by positivity) (hIr (m + j)).1 _
      simpa using (hr.comp (tendsto_add_atTop_nat j)).const_mul C₀

theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε),
    (_root_.YMFlow.M2.KmAll.Stmt N ε K) → (_root_.YMFlow.Fluctuation.Stmt N ε K) →
    (_root_.YMFlow.Symbols.Stmt N ε K) → (_root_.YMFlow.Lift.Stmt N ε K) →
    _root_.YMFlow.M2.LiftAll.Stmt N ε K := by
  intro N ε K hKm hFl _ hLift
  obtain ⟨c, C, hc, hC, hL⟩ := hLift
  exact ⟨c, C, hc, hC, fun j => ⟨fun m => hL m j, fun Kinf hKinf =>
    inf_body K hKm hFl hc hC hL j Kinf hKinf⟩⟩

end YMFlow.M2.Proofs.LiftAll
