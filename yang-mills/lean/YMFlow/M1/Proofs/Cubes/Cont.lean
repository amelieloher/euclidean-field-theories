module

public import YMFlow.M1.Proofs.Cubes.FlowS
public import YMFlow.Defs.Measure
import YMFlow.Lib.Misc.Misc01
import YMFlow.Lib.SUChart.SUChart06

/-!
# Cubes: continuity of `S`, the closed set `𝒢₀`, and perturbation of holonomies

By the mean value bound and the rows of Statement 5.6, `|S(V) - S(U)| ≤ K Σ_e |V_e U_e⁻¹|`, so `S` is
continuous. `|U(p)| ≤ |U'(p)| + 4ρ` if `|U_e U'_e⁻¹| ≤ ρ` on the links of `p`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace YMFlow.M1.Cubes

open YMFlow

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- The Lipschitz bound of `S`. -/
theorem S_lip {Clog : ℝ} (hlog : ∀ W : SU N, ∃ A : Lie N, expSU A = W ∧ ‖A‖ ≤ Clog * absSU W)
    (hC : 0 ≤ Clog) (F : Flow K) (m : ℕ) (hm : F.Def m) {Cr : ℝ} (hCr : 0 ≤ Cr)
    (hrows : RowsAt F m hm Cr) (U V : Field (Torus (F.side m)) (SU N)) (ρ : ℝ)
    (hρ : ∀ e, absSU (V e * (U e)⁻¹) ≤ ρ) (hρ0 : 0 ≤ ρ) :
    |F.S m hm V - F.S m hm U| ≤
      (Fintype.card (Link (Torus (F.side m))) : ℝ) * (Cr * F.βs m ^ 2) * (Clog * ρ) := by
  classical
  obtain ⟨hsum, -, hdep, hck, -, -, hrow⟩ := hrows
  set T := fun i => F.rowTerm m hm i
  set g := fun i => T i V - T i U with hg
  have hG : HasSum g (F.S m hm V - F.S m hm U) := by
    have := (hsum V).sub (hsum U)
    simpa using this
  rw [← hG.tsum_eq]
  have habs : Summable fun i => |g i| := hG.summable.abs
  refine (show |∑' i, g i| ≤ ∑' i, |g i| by
    simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (f := g) (by simpa using habs)).trans ?_
  have hpt : ∀ i, ENNReal.ofReal |g i| ≤ ∑ e, (if e ∈ rowSupp i then
      supDeriv (T i) (rowSupp i) 1 * ENNReal.ofReal (Clog * ρ) else 0) := by
    intro i
    by_cases hne : (rowSupp i).Nonempty
    · obtain ⟨e0, he0⟩ := hne
      have h1 := mvt hlog hC (T i) (rowSupp i) (hdep i) (fun W => (hck i W).of_le (by norm_num)) U V ρ
        (fun e _ => hρ e)
      refine h1.trans (le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun e =>
        if e ∈ rowSupp i then supDeriv (T i) (rowSupp i) 1 * ENNReal.ofReal (Clog * ρ) else 0)
        (fun _ _ => bot_le) (Finset.mem_univ e0)))
      simp [he0]
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have : T i V = T i U := hdep i V U (fun e he => by simp [hne] at he)
      simp [hg, this]
  have htot : ∑' i, ENNReal.ofReal |g i| ≤
      (Fintype.card (Link (Torus (F.side m))) : ℝ≥0∞) * ENNReal.ofReal (Cr * F.βs m ^ 2) *
        ENNReal.ofReal (Clog * ρ) := by
    calc ∑' i, ENNReal.ofReal |g i|
        ≤ ∑' i, ∑ e, (if e ∈ rowSupp i then
            supDeriv (T i) (rowSupp i) 1 * ENNReal.ofReal (Clog * ρ) else 0) :=
          ENNReal.tsum_le_tsum hpt
      _ = ∑ e, ∑' i, (if e ∈ rowSupp i then
            supDeriv (T i) (rowSupp i) 1 * ENNReal.ofReal (Clog * ρ) else 0) :=
          Summable.tsum_finsetSum fun _ _ => ENNReal.summable
      _ = ∑ e, (∑' i, if e ∈ rowSupp i then supDeriv (T i) (rowSupp i) 1 else 0) *
            ENNReal.ofReal (Clog * ρ) := by
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [← ENNReal.tsum_mul_right]
          refine tsum_congr fun i => ?_
          split_ifs <;> simp
      _ ≤ ∑ _e : Link (Torus (F.side m)), ENNReal.ofReal (Cr * F.βs m ^ 2) *
            ENNReal.ofReal (Clog * ρ) := by
          gcongr with e
          exact (hrow e).2 1 (by norm_num)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
  have hb := βs_pos F m hm
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),
    ENNReal.ofReal_tsum_of_nonneg (fun i => abs_nonneg _) habs]
  refine htot.trans (le_of_eq ?_)
  have e1 : ENNReal.ofReal ((Fintype.card (Link (Torus (F.side m))) : ℝ) * (Cr * F.βs m ^ 2) *
      (Clog * ρ)) = (Fintype.card (Link (Torus (F.side m))) : ℝ≥0∞) *
        ENNReal.ofReal (Cr * F.βs m ^ 2) * ENNReal.ofReal (Clog * ρ) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_natCast]
  exact e1.symm

/-- `S` is continuous. -/
theorem S_continuous {Clog : ℝ} (hlog : ∀ W : SU N, ∃ A : Lie N, expSU A = W ∧ ‖A‖ ≤ Clog * absSU W)
    (hC : 0 ≤ Clog) (hN : 0 < N) (F : Flow K) (m : ℕ) (hm : F.Def m) {Cr : ℝ} (hCr : 0 ≤ Cr)
    (hrows : RowsAt F m hm Cr) : Continuous (F.S m hm) := by
  rw [continuous_iff_continuousAt]
  intro U
  set Kc := (Fintype.card (Link (Torus (F.side m))) : ℝ) * (Cr * F.βs m ^ 2) * Clog
  set φ : Field (Torus (F.side m)) (SU N) → ℝ := fun V => ∑ e, absSU (V e * (U e)⁻¹) with hφ
  have hφc : Continuous φ :=
    continuous_finsetSum _ fun e _ => Lib.Misc.continuous_absSU.comp
      ((continuous_apply e).mul continuous_const)
  have hφ0 : φ U = 0 := by simp [hφ, Lib.SUChart.absSU_one' hN]
  have key : ∀ V, |F.S m hm V - F.S m hm U| ≤ Kc * φ V := by
    intro V
    have h := S_lip hlog hC F m hm hCr hrows U V (φ V)
      (fun e => Finset.single_le_sum (f := fun e => absSU (V e * (U e)⁻¹))
        (fun e _ => Real.sqrt_nonneg _) (Finset.mem_univ e))
      (Finset.sum_nonneg fun e _ => Real.sqrt_nonneg _)
    calc _ ≤ _ := h
      _ = Kc * φ V := by ring
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun V => key V) ?_
  have := (show Continuous fun V => Kc * φ V from continuous_const.mul hφc).tendsto U
  simpa [hφ0] using this

/-- `d(ab, a'b') ≤ d(a, a') + d(b, b')` for `d(a, a') = |a a'⁻¹|`. -/
theorem dist_mul (hprod : ∀ V W : SU N, absSU (V * W) ≤ absSU V + absSU W)
    (hconj : ∀ V g : SU N, absSU (g * V * g⁻¹) = absSU V) (a a' b b' : SU N) :
    absSU (a * b * (a' * b')⁻¹) ≤ absSU (a * a'⁻¹) + absSU (b * b'⁻¹) := by
  have e : a * b * (a' * b')⁻¹ = (a * (b * b'⁻¹) * a⁻¹) * (a * a'⁻¹) := by group
  rw [e]
  have := hprod (a * (b * b'⁻¹) * a⁻¹) (a * a'⁻¹)
  rw [hconj] at this
  linarith

theorem dist_inv (hconj : ∀ V g : SU N, absSU (g * V * g⁻¹) = absSU V)
    (hinv : ∀ V : SU N, absSU V⁻¹ = absSU V) (a a' : SU N) :
    absSU (a⁻¹ * (a'⁻¹)⁻¹) = absSU (a * a'⁻¹) := by
  have e : a⁻¹ * (a'⁻¹)⁻¹ = a⁻¹ * (a * a'⁻¹)⁻¹ * a⁻¹⁻¹ := by group
  rw [e, hconj, hinv]

theorem abs_le_dist (hprod : ∀ V W : SU N, absSU (V * W) ≤ absSU V + absSU W) (a a' : SU N) :
    absSU a ≤ absSU a' + absSU (a * a'⁻¹) := by
  have e : a = (a * a'⁻¹) * a' := by group
  have := hprod (a * a'⁻¹) a'
  rw [← e] at this
  linarith

/-- Perturbation of a holonomy. -/
theorem hol_perturb (hprod : ∀ V W : SU N, absSU (V * W) ≤ absSU V + absSU W)
    (hconj : ∀ V g : SU N, absSU (g * V * g⁻¹) = absSU V)
    (hinv : ∀ V : SU N, absSU V⁻¹ = absSU V) {L : ℕ+} (U U' : Field (Torus L) (SU N))
    (p : Plaq (Torus L)) {ρ : ℝ} (h : ∀ l, absSU (U (p.links l) * (U' (p.links l))⁻¹) ≤ ρ) :
    absSU (hol U p) ≤ absSU (hol U' p) + 4 * ρ := by
  have h0 : absSU (U (p.1, p.2.1.1) * (U' (p.1, p.2.1.1))⁻¹) ≤ ρ := h 0
  have h1 : absSU (U (p.1 + unit p.2.1.1, p.2.1.2) * (U' (p.1 + unit p.2.1.1, p.2.1.2))⁻¹) ≤ ρ :=
    h 1
  have h2 : absSU (U (p.1 + unit p.2.1.2, p.2.1.1) * (U' (p.1 + unit p.2.1.2, p.2.1.1))⁻¹) ≤ ρ :=
    h 2
  have h3 : absSU (U (p.1, p.2.1.2) * (U' (p.1, p.2.1.2))⁻¹) ≤ ρ := h 3
  have hd := abs_le_dist hprod (hol U p) (hol U' p)
  have k1 := dist_mul hprod hconj (U (p.1, p.2.1.1) * U (p.1 + unit p.2.1.1, p.2.1.2) *
    (U (p.1 + unit p.2.1.2, p.2.1.1))⁻¹) (U' (p.1, p.2.1.1) * U' (p.1 + unit p.2.1.1, p.2.1.2) *
    (U' (p.1 + unit p.2.1.2, p.2.1.1))⁻¹) (U (p.1, p.2.1.2))⁻¹ (U' (p.1, p.2.1.2))⁻¹
  have k2 := dist_mul hprod hconj (U (p.1, p.2.1.1) * U (p.1 + unit p.2.1.1, p.2.1.2))
    (U' (p.1, p.2.1.1) * U' (p.1 + unit p.2.1.1, p.2.1.2))
    (U (p.1 + unit p.2.1.2, p.2.1.1))⁻¹ (U' (p.1 + unit p.2.1.2, p.2.1.1))⁻¹
  have k3 := dist_mul hprod hconj (U (p.1, p.2.1.1)) (U' (p.1, p.2.1.1))
    (U (p.1 + unit p.2.1.1, p.2.1.2)) (U' (p.1 + unit p.2.1.1, p.2.1.2))
  rw [dist_inv hconj hinv] at k1 k2
  have e1 : hol U p = U (p.1, p.2.1.1) * U (p.1 + unit p.2.1.1, p.2.1.2) *
    (U (p.1 + unit p.2.1.2, p.2.1.1))⁻¹ * (U (p.1, p.2.1.2))⁻¹ := rfl
  have e2 : hol U' p = U' (p.1, p.2.1.1) * U' (p.1 + unit p.2.1.1, p.2.1.2) *
    (U' (p.1 + unit p.2.1.2, p.2.1.1))⁻¹ * (U' (p.1, p.2.1.2))⁻¹ := rfl
  rw [← e1, ← e2] at k1
  linarith

end YMFlow.M1.Cubes
