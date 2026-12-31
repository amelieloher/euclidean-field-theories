module

public import SigmaModel.Statements.Drift.Map
public import SigmaModel.Proofs.Obs.FreeStep.Taylor

/-!
# Scalar inputs to the Schur map

The strip norm controls weighted kernel moments, as used in L2315 and L2328–L2332.
-/

public section

open scoped ENNReal

namespace SigmaModel.DriftSchur

open FreeStep

theorem stripKernel {h : ℝ} {κ : Lattice → ℝ} (hh : 0 < h)
    (hs : Summable (fun x => |κ x| * Real.exp (h * latticeSize x)))
    (he : ∀ x, κ (-x) = κ x) :
    ∃ B : ℝ, Bg.StripSymbol h B (waveSymbol κ) ∧
      (∀ p ∈ Bg.momentumStrip h, waveSymbol κ p = driftStripSymbol κ p) ∧
      Bg.planeCoeff (fun p => waveSymbol κ (realMomentum p)) = fun x => (κ x : ℂ) := by
  have hs' : Summable (fun x => Real.exp (h * latticeSize x) * ‖(κ x : ℂ)‖) := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, mul_comm] using hs
  obtain ⟨hb, hw, hc⟩ := Bg.KernelSymbol.proof h _ hh (fun x => (κ x : ℂ)) hs' le_rfl
  exact ⟨_, hb, fun p hp => waveSymbol_eq_cos he p (hw p hp), hc⟩

private theorem stripKernel_of_bound {h B : ℝ} {κ : Lattice → ℝ} (hh : 0 < h)
    (hB : 0 ≤ B) (hs : Summable (fun x => |κ x| * Real.exp (h * latticeSize x)))
    (he : ∀ x, κ (-x) = κ x) (hb : driftStripNorm κ h ≤ ENNReal.ofReal B) :
    Bg.StripSymbol h B (waveSymbol κ) ∧
      Bg.planeCoeff (fun p => waveSymbol κ (realMomentum p)) = fun x => (κ x : ℂ) := by
  obtain ⟨_, hw, heq, hc⟩ := stripKernel hh hs he
  refine ⟨⟨hw.1, hw.2.1, fun p hp => ?_⟩, hc⟩
  rw [heq p hp, ← ENNReal.ofReal_le_ofReal_iff hB]
  unfold driftStripNorm at hb
  exact (le_iSup₂_of_le p hp le_rfl).trans hb

theorem stripKernelDecay {h B : ℝ} {κ : Lattice → ℝ} (hh : 0 < h) (hB : 0 ≤ B)
    (hs : Summable (fun x => |κ x| * Real.exp (h * latticeSize x)))
    (he : ∀ x, κ (-x) = κ x) (hb : driftStripNorm κ h ≤ ENNReal.ofReal B) :
    ∀ x, |κ x| ≤ B * Real.exp (-(h / 2) * latticeSize x) := by
  obtain ⟨hw, hc⟩ := stripKernel_of_bound hh hB hs he hb
  obtain ⟨_, _, hd⟩ := Bg.StripCoefficientDecay.proof h 0 le_rfl hh
  intro x
  have hx := (hd B hB (waveSymbol κ) hw).1 x (h / 2) (by positivity) (by linarith)
  rw [hc, Complex.norm_real, Real.norm_eq_abs] at hx
  exact hx

private theorem latticeSize_nonneg (x : Lattice) : 0 ≤ latticeSize x :=
  Finset.sum_nonneg fun i _ => abs_nonneg (x i : ℝ)

private theorem moment_le {s r : ℝ} (hs : 0 ≤ s) (hr : 0 < r) (n : ℕ) :
    s ^ n ≤ (n.factorial / r ^ n) * Real.exp (r * s) := by
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have he := Real.pow_div_factorial_le_exp (r * s) (mul_nonneg hr.le hs) n
  rw [mul_pow, div_le_iff₀ hf] at he
  rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hr n)]
  exact (mul_comm _ _).le.trans (he.trans_eq (mul_comm _ _))

theorem stripMomentBound {h : ℝ} (hh : 0 < h) (n : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ {B : ℝ} {κ : Lattice → ℝ}, 0 ≤ B →
      Summable (fun x => |κ x| * Real.exp (h * latticeSize x)) →
      (∀ x, κ (-x) = κ x) → driftStripNorm κ h ≤ ENNReal.ofReal B →
      let m := fun x => |κ x| * (latticeSize x ^ n * Real.exp (h / 4 * latticeSize x))
      Summable m ∧ (∑' x, m x) ≤ M * B := by
  obtain ⟨C, hC, hdec⟩ := Bg.StripCoefficientDecay.proof h (h / 2) (by positivity) (by linarith)
  let K : ℝ := n.factorial / (h / 4) ^ n
  have hK : 0 < K := by
    have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
    dsimp [K]
    positivity
  refine ⟨K * C, by positivity, ?_⟩
  intro B κ hB hs he hb m
  obtain ⟨hf, hcoeff⟩ := stripKernel_of_bound hh hB hs he hb
  obtain ⟨_, hm, hsum⟩ := hdec B hB (waveSymbol κ) hf
  simp only [hcoeff, Complex.norm_real, Real.norm_eq_abs] at hm hsum
  have hle (x : Lattice) :
      m x ≤ K * (Real.exp (h / 2 * latticeSize x) * |κ x|) := by
    have hx := moment_le (latticeSize_nonneg x) (show 0 < h / 4 by positivity) n
    have heq : h / 2 * latticeSize x = h / 4 * latticeSize x + h / 4 * latticeSize x :=
      by ring
    rw [heq, Real.exp_add]
    calc
      m x ≤ |κ x| * ((K * Real.exp (h / 4 * latticeSize x)) *
          Real.exp (h / 4 * latticeSize x)) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hx (by positivity))
          (abs_nonneg _)
      _ = _ := by ring
  have hm' : Summable m := (hm.mul_left K).of_nonneg_of_le
    (fun x => mul_nonneg (abs_nonneg _) (by dsimp [latticeSize]; positivity)) hle
  exact ⟨hm', (hm'.tsum_le_tsum hle (hm.mul_left K)).trans
    (by
      rw [tsum_mul_left, mul_assoc]
      exact mul_le_mul_of_nonneg_left hsum hK.le)⟩

theorem weighted_sub {r : ℝ} {κ κ' : Lattice → ℝ}
    (hκ : Summable (fun x => |κ x| * Real.exp (r * latticeSize x)))
    (hκ' : Summable (fun x => |κ' x| * Real.exp (r * latticeSize x))) :
    Summable (fun x => |(κ - κ') x| * Real.exp (r * latticeSize x)) := by
  refine (hκ.add hκ').of_nonneg_of_le (fun x => mul_nonneg (abs_nonneg _) (by positivity)) ?_
  intro x
  dsimp
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (abs_sub _ _) (Real.exp_pos _).le

private theorem summable_kernel {r : ℝ} (hr : 0 ≤ r) {κ : Lattice → ℝ}
    (hs : Summable (fun x => |κ x| * Real.exp (r * latticeSize x))) :
    Summable (fun x => |κ x|) :=
  hs.of_nonneg_of_le (fun _ => abs_nonneg _) fun x =>
    le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp (mul_nonneg hr (latticeSize_nonneg x)))

private theorem summable_real_wave {κ : Lattice → ℝ} (hs : Summable (fun x => |κ x|))
    (p : Fin 2 → ℝ) :
    Summable (fun x => κ x * Real.cos (∑ i, p i * (x i : ℝ))) := by
  apply Summable.of_norm
  refine hs.of_nonneg_of_le (fun x => norm_nonneg _) fun x => ?_
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

private theorem real_symbol_sub {κ κ' : Lattice → ℝ}
    (hκ : Summable (fun x => |κ x|)) (hκ' : Summable (fun x => |κ' x|))
    (p : Fin 2 → ℝ) : formSymbol (κ - κ') p = formSymbol κ p - formSymbol κ' p := by
  unfold formSymbol
  simp only [Pi.sub_apply, sub_mul]
  exact (summable_real_wave hκ p).tsum_sub (summable_real_wave hκ' p)

private theorem norm_phase_le (p : Fin 2 → ℝ) (x : Lattice) :
    |∑ i, p i * (x i : ℝ)| ≤ ‖p‖ * latticeSize x := by
  rw [latticeSize, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul, ← Real.norm_eq_abs (p i)]
  exact mul_le_mul_of_nonneg_right (norm_le_pi_norm p i) (abs_nonneg _)

private theorem norm_sq_le_sum_sq (p : Fin 2 → ℝ) :
    ‖p‖ ^ 2 ≤ ∑ i, p i ^ 2 := by
  have hn : 0 ≤ ∑ j, p j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg (p j)
  have hnorm (i : Fin 2) : ‖p i‖ ≤ √(∑ j, p j ^ 2) := by
    rw [Real.le_sqrt (norm_nonneg _) hn, Real.norm_eq_abs, sq_abs]
    exact Finset.single_le_sum (fun j _ => sq_nonneg (p j)) (Finset.mem_univ i)
  have hp := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg (∑ j, p j ^ 2))).mpr hnorm
  exact (pow_le_pow_left₀ (norm_nonneg _) hp 2).trans_eq
    (Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg (p j)))

private theorem real_symbol_quadratic_bound {κ : Lattice → ℝ}
    (hκ : Summable (fun x => |κ x|)) (hz : (∑' x, κ x) = 0)
    (hm : Summable (fun x => |κ x| * latticeSize x ^ 2)) (p : Fin 2 → ℝ) :
    |formSymbol κ p| ≤ (∑' x, |κ x| * latticeSize x ^ 2) * (∑ i, p i ^ 2) / 2 := by
  let f (x : Lattice) := κ x * (Real.cos (∑ i, p i * (x i : ℝ)) - 1)
  let t := (∑ i, p i ^ 2) / 2
  have ht : 0 ≤ t := div_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg (p i)) (by norm_num)
  have hle (x : Lattice) : |f x| ≤ (|κ x| * latticeSize x ^ 2) * t := by
    let y := ∑ i, p i * (x i : ℝ)
    have hcos : |Real.cos y - 1| ≤ y ^ 2 / 2 := by
      rw [abs_of_nonpos (sub_nonpos.mpr (Real.cos_le_one y))]
      linarith [Real.one_sub_sq_div_two_le_cos (x := y)]
    have hy : y ^ 2 ≤ (∑ i, p i ^ 2) * latticeSize x ^ 2 := by
      rw [← sq_abs y]
      calc
        _ ≤ (‖p‖ * latticeSize x) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg y) (norm_phase_le p x) 2
        _ = ‖p‖ ^ 2 * latticeSize x ^ 2 := mul_pow _ _ _
        _ ≤ _ := mul_le_mul_of_nonneg_right (norm_sq_le_sum_sq p) (sq_nonneg _)
    change |κ x * (Real.cos y - 1)| ≤ _
    rw [abs_mul]
    calc
      _ ≤ |κ x| * (y ^ 2 / 2) := mul_le_mul_of_nonneg_left hcos (abs_nonneg _)
      _ ≤ |κ x| * (((∑ i, p i ^ 2) * latticeSize x ^ 2) / 2) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hy (by norm_num)) (abs_nonneg _)
      _ = _ := by dsimp [t]; ring
  have hf : Summable (fun x => |f x|) :=
    (hm.mul_right t).of_nonneg_of_le (fun _ => abs_nonneg _) hle
  have hf' : (∑' x, f x) = formSymbol κ p := by
    simp only [f, mul_sub, mul_one]
    have hκ' : Summable κ := Summable.of_norm (by simpa only [Real.norm_eq_abs] using hκ)
    rw [(summable_real_wave hκ p).tsum_sub hκ', hz, sub_zero]
    rfl
  rw [← hf']
  have habs : |∑' x, f x| ≤ ∑' x, |f x| := by
    simpa only [Real.norm_eq_abs] using
      (norm_tsum_le_tsum_norm (f := f) (by simpa only [Real.norm_eq_abs] using hf))
  refine habs.trans ((hf.tsum_le_tsum hle (hm.mul_right t)).trans_eq ?_)
  rw [tsum_mul_right]
  exact mul_div_assoc _ _ _ |>.symm

theorem inputElliptic (F : FormClass) {h : ℝ} (hh : 0 < h) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ κ, IsDriftScalar F h ε κ → ∀ p : Fin 2 → ℝ,
      (∀ i, |p i| ≤ Real.pi) → (F.lower / 2) * latticeSymbol p ≤ formSymbol κ p ∧
        formSymbol κ p ≤ (F.upper + F.lower / 2) * latticeSymbol p := by
  obtain ⟨M, hM, hm⟩ := stripMomentBound hh 2
  let ε := (F.lower * (4 / Real.pi ^ 2)) / M
  have hpos : 0 < ε := by
    have := F.lower_pos
    have := Real.pi_pos
    dsimp [ε]
    positivity
  refine ⟨ε, hpos, ?_⟩
  intro κ hκ p hp
  obtain ⟨hκ, hsum, hsym, κ₀, h₀, hκ₀, hclose⟩ := hκ
  have hsum₀ : (∑' x, κ₀ x) = 0 := by
    have hz := h₀.elliptic 0 (fun _ => by simp [Real.pi_pos.le])
    simp only [latticeSymbol, Pi.zero_apply, Real.cos_zero, mul_one, sub_self,
      Finset.sum_const_zero, mul_zero] at hz
    simpa [formSymbol] using le_antisymm hz.2 hz.1
  have ht : ∀ x, (κ - κ₀) (quarterTurn x) = (κ - κ₀) x :=
    fun x => by simp only [Pi.sub_apply, (hsym x).1, h₀.turn]
  have hd := weighted_sub hκ hκ₀
  obtain ⟨hm', hbound⟩ := hm hpos.le hd (even_of_turn ht) hclose
  have hd0 := summable_kernel hh.le hd
  have hzero : (∑' x, (κ - κ₀) x) = 0 := by
    have h1 : Summable κ := Summable.of_norm
      (by simpa only [Real.norm_eq_abs] using summable_kernel hh.le hκ)
    have h2 : Summable κ₀ := Summable.of_norm
      (by simpa only [Real.norm_eq_abs] using summable_kernel hh.le hκ₀)
    simp only [Pi.sub_apply, h1.tsum_sub h2, hsum, hsum₀, sub_zero]
  have hm0 : Summable (fun x => |(κ - κ₀) x| * latticeSize x ^ 2) := by
    refine hm'.of_nonneg_of_le (fun _ => by positivity) fun x => ?_
    rw [← mul_assoc]
    exact le_mul_of_one_le_right (by positivity)
      (Real.one_le_exp (mul_nonneg (by positivity) (latticeSize_nonneg x)))
  have hsum2 : (∑' x, |(κ - κ₀) x| * latticeSize x ^ 2) ≤ M * ε := by
    refine (hm0.tsum_le_tsum ?_ hm').trans hbound
    intro x
    rw [← mul_assoc]
    exact le_mul_of_one_le_right (by positivity)
      (Real.one_le_exp (mul_nonneg (by positivity) (latticeSize_nonneg x)))
  have hdist := real_symbol_quadratic_bound hd0 hzero hm0 p
  rw [real_symbol_sub (summable_kernel hh.le hκ) (summable_kernel hh.le hκ₀)] at hdist
  have hquad := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg (p i)
  have hε : M * ε = F.lower * (4 / Real.pi ^ 2) := by
    rw [mul_comm M, div_mul_cancel₀ _ hM.ne']
  have hdist' : |formSymbol κ p - formSymbol κ₀ p| ≤ F.lower / 2 * latticeSymbol p := by
    calc
      _ ≤ (M * ε) * (∑ i, p i ^ 2) / 2 := hdist.trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hsum2 hquad) (by norm_num))
      _ = (F.lower / 2) * ((4 / Real.pi ^ 2) * (∑ i, p i ^ 2)) := by rw [hε]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (latticeSymbol_ge_square p hp)
        (by have := F.lower_pos; positivity)
  obtain ⟨hlo, hup⟩ := h₀.elliptic p hp
  obtain ⟨hdlo, hdup⟩ := abs_le.mp hdist'
  constructor <;> linarith

private theorem inputMoment_of_close {F : FormClass} {h M ε : ℝ} {n : ℕ}
    (hsmall : h ≤ F.rate) {κ κ₀ : Lattice → ℝ} (h₀ : IsForm F κ₀)
    (hm : Summable
      (fun x => |(κ - κ₀) x| * (latticeSize x ^ n * Real.exp (h / 4 * latticeSize x))))
    (hbound : (∑' x, |(κ - κ₀) x| * (latticeSize x ^ n *
      Real.exp (h / 4 * latticeSize x))) ≤ M * ε) :
    let f := fun x => |κ x| * (latticeSize x ^ n * Real.exp (h / 4 * latticeSize x))
    Summable f ∧ (∑' x, f x) ≤ M * ε + n.factorial / (F.rate / 4) ^ n * F.upper := by
  intro f
  let d x := |(κ - κ₀) x| * (latticeSize x ^ n * Real.exp (h / 4 * latticeSize x))
  let b x := |κ₀ x| * (latticeSize x ^ n * Real.exp (F.rate / 4 * latticeSize x))
  have hle (x : Lattice) : f x ≤ d x + b x := by
    let W := latticeSize x ^ n * Real.exp (h / 4 * latticeSize x)
    have hW : 0 ≤ W := mul_nonneg (pow_nonneg (latticeSize_nonneg x) _) (Real.exp_pos _).le
    have hx : |κ x| ≤ |(κ - κ₀) x| + |κ₀ x| := by
      simpa only [Pi.sub_apply, sub_add_cancel] using abs_add_le (κ x - κ₀ x) (κ₀ x)
    change |κ x| * W ≤ |(κ - κ₀) x| * W + b x
    refine (mul_le_mul_of_nonneg_right hx hW).trans ?_
    rw [add_mul]
    apply add_le_add_right
    unfold W b
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr ?_) (pow_nonneg (latticeSize_nonneg x) _)) (abs_nonneg _)
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hsmall (by norm_num))
      (latticeSize_nonneg x)
  obtain ⟨hb, hbase⟩ := form_moments h₀ n
  have hf := (hm.add hb).of_nonneg_of_le
    (fun x => mul_nonneg (abs_nonneg _) (mul_nonneg (pow_nonneg (latticeSize_nonneg x) _)
      (Real.exp_pos _).le)) hle
  refine ⟨hf, (hf.tsum_le_tsum hle (hm.add hb)).trans ?_⟩
  change (∑' x, (d x + b x)) ≤ _
  rw [show (∑' x, (d x + b x)) = (∑' x, d x) + (∑' x, b x) from hm.tsum_add hb]
  exact add_le_add hbound hbase

theorem inputMomentBound (F : FormClass) (n : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ h : ℝ, 0 < h → h ≤ F.rate →
    ∃ ε : ℝ, 0 < ε ∧ ∀ κ, IsDriftScalar F h ε κ →
      let f := fun x => |κ x| * (latticeSize x ^ n * Real.exp (h / 4 * latticeSize x))
      Summable f ∧ (∑' x, f x) ≤ B := by
  refine ⟨1 + n.factorial / (F.rate / 4) ^ n * max 0 F.upper, by
    have := F.rate_pos
    positivity, ?_⟩
  intro h hh hsmall
  obtain ⟨M, hM, hm⟩ := stripMomentBound hh n
  refine ⟨M⁻¹, inv_pos.mpr hM, ?_⟩
  intro κ hκ
  obtain ⟨hκ, _, hsym, κ₀, h₀, hκ₀, hclose⟩ := hκ
  have ht : ∀ x, (κ - κ₀) (quarterTurn x) = (κ - κ₀) x :=
    fun x => by simp only [Pi.sub_apply, (hsym x).1, h₀.turn]
  obtain ⟨hd, hbound⟩ := hm (inv_pos.mpr hM).le
    (weighted_sub hκ hκ₀) (even_of_turn ht) hclose
  obtain ⟨hf, hsum⟩ := inputMoment_of_close hsmall h₀ hd hbound
  refine ⟨hf, hsum.trans ?_⟩
  rw [mul_inv_cancel₀ hM.ne']
  have hK : 0 ≤ (n.factorial : ℝ) / (F.rate / 4) ^ n := by
    have := F.rate_pos
    positivity
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_max_right 0 F.upper) hK)

private def latticeRotation : Lattice ≃ Lattice where
  toFun := quarterTurn
  invFun := fun x => ![x 1, -x 0]
  left_inv x := by ext i; fin_cases i <;> simp [quarterTurn]
  right_inv x := by ext i; fin_cases i <;> simp [quarterTurn]

private theorem moment_coord_sq {κ : Lattice → ℝ}
    (hm : Summable (fun x => |κ x| * latticeSize x ^ 2)) (i j : Fin 2) :
    Summable (fun x => (x i : ℝ) * (x j : ℝ) * κ x) := by
  apply Summable.of_norm
  refine hm.of_nonneg_of_le (fun _ => norm_nonneg _) fun x => ?_
  have hcoord (k : Fin 2) : |(x k : ℝ)| ≤ latticeSize x :=
    Finset.single_le_sum (fun l _ => abs_nonneg (x l : ℝ)) (Finset.mem_univ k)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, mul_comm (|κ x|), pow_two]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (hcoord i) (hcoord j) (abs_nonneg _) (latticeSize_nonneg x)) (abs_nonneg _)

private theorem moment_same {κ : Lattice → ℝ} (hκ : ∀ x, κ (quarterTurn x) = κ x) :
    (∑' x, (x 1 : ℝ) ^ 2 * κ x) = ∑' x, (x 0 : ℝ) ^ 2 * κ x := by
  have h := latticeRotation.tsum_eq (fun x => (x 0 : ℝ) ^ 2 * κ x)
  change (∑' x, (quarterTurn x 0 : ℝ) ^ 2 * κ (quarterTurn x)) = _ at h
  simp only [hκ] at h
  simpa only [quarterTurn, Matrix.cons_val_zero, Int.cast_neg, neg_sq] using h

private theorem moment_cross {κ : Lattice → ℝ} (hκ : ∀ x, κ (quarterTurn x) = κ x) :
    (∑' x, (x 0 : ℝ) * (x 1 : ℝ) * κ x) = 0 := by
  have h := latticeRotation.tsum_eq (fun x => (x 0 : ℝ) * (x 1 : ℝ) * κ x)
  change (∑' x, (quarterTurn x 0 : ℝ) * (quarterTurn x 1 : ℝ) * κ (quarterTurn x)) = _ at h
  have ht (x : Lattice) : (quarterTurn x 0 : ℝ) * (quarterTurn x 1 : ℝ) * κ (quarterTurn x) =
      -((x 0 : ℝ) * (x 1 : ℝ) * κ x) := by
    rw [hκ]
    simp only [quarterTurn, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Int.cast_neg]
    ring
  rw [tsum_congr ht, tsum_neg] at h
  linarith

theorem quadratic_eq_affine {κ : Lattice → ℝ}
    (hm : Summable (fun x => |κ x| * latticeSize x ^ 2))
    (hκ : ∀ x, κ (quarterTurn x) = κ x) (p : Fin 2 → ℂ) :
    (∑' x, -(κ x : ℂ) * (∑ i, p i * (x i : ℂ)) ^ 2 / 2) =
      (driftAffine κ : ℂ) * momentumSquare p := by
  let m (i j : Fin 2) (x : Lattice) := (x i : ℝ) * (x j : ℝ) * κ x
  let f (i j : Fin 2) (x : Lattice) := (p i * p j) * (m i j x : ℂ)
  have hs (i j : Fin 2) : Summable (m i j) := moment_coord_sq hm i j
  have hf (i j : Fin 2) : Summable (f i j) :=
    (Complex.ofRealCLM.summable (hs i j)).mul_left _
  have he (x : Lattice) :
      -(κ x : ℂ) * (∑ i, p i * (x i : ℂ)) ^ 2 / 2 =
        -(f 0 0 x + 2 * f 0 1 x + f 1 1 x) / 2 := by
    simp only [f, m, Complex.ofReal_mul, Complex.ofReal_intCast, Fin.sum_univ_two]
    ring
  rw [tsum_congr he, tsum_div_const, tsum_neg]
  rw [((hf 0 0).add ((hf 0 1).mul_left 2)).tsum_add (hf 1 1),
    (hf 0 0).tsum_add ((hf 0 1).mul_left 2)]
  have hsum (i j : Fin 2) : (∑' x, f i j x) = p i * p j * (↑(∑' x, m i j x) : ℂ) := by
    rw [show (∑' x, f i j x) = (p i * p j) * ∑' x, (m i j x : ℂ) from tsum_mul_left]
    exact congrArg ((p i * p j) * ·) (Complex.ofRealCLM.map_tsum (hs i j)).symm
  rw [tsum_mul_left (f := f 0 1), hsum, hsum, hsum]
  have hcross : (∑' x, m 0 1 x) = 0 := moment_cross hκ
  have hdiag : (∑' x, m 1 1 x) = ∑' x, m 0 0 x := by simpa only [m, pow_two] using moment_same hκ
  rw [hcross, hdiag]
  simp only [m, ← pow_two, driftAffine, momentumSquare, Fin.sum_univ_two,
    Complex.ofReal_zero, mul_zero, add_zero, Complex.ofReal_div, Complex.ofReal_neg,
    Complex.ofReal_ofNat]
  ring

private noncomputable def phase (p : Fin 2 → ℂ) (x : Lattice) : ℂ :=
  ∑ i, p i * (x i : ℂ)

private theorem phase_bound (p : Fin 2 → ℂ) (x : Lattice) :
    ‖phase p x‖ ≤ ‖p‖ * latticeSize x := by
  rw [phase, latticeSize, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul, Complex.norm_intCast]
  exact mul_le_mul_of_nonneg_right (norm_le_pi_norm _ _) (abs_nonneg _)

private theorem summed_quadratic_summable {κ : Lattice → ℝ}
    (hm : Summable (fun x => |κ x| * latticeSize x ^ 2)) (p : Fin 2 → ℂ) :
    Summable (fun x => -(κ x : ℂ) * phase p x ^ 2 / 2) := by
  apply Summable.of_norm
  refine (hm.mul_left (‖p‖ ^ 2)).of_nonneg_of_le (fun _ => norm_nonneg _) fun x => ?_
  simp only [norm_div, norm_mul, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    show ‖(2 : ℂ)‖ = 2 by norm_num]
  refine (div_le_self (by positivity) (by norm_num)).trans ?_
  have hx := pow_le_pow_left₀ (norm_nonneg _) (phase_bound p x) 2
  rw [mul_pow] at hx
  exact (mul_le_mul_of_nonneg_left hx (abs_nonneg _)).trans_eq (by ring)

private theorem cosine_remainder_summable {r : ℝ} {κ : Lattice → ℝ}
    (hm : Summable (fun x => |κ x| * (latticeSize x ^ 4 * Real.exp (r * latticeSize x))))
    {p : Fin 2 → ℂ} (hp : ‖p‖ ≤ r) :
    let m := fun x => |κ x| * (latticeSize x ^ 4 * Real.exp (r * latticeSize x))
    let f := fun x => (κ x : ℂ) * (Complex.cos (phase p x) - (1 - phase p x ^ 2 / 2))
    Summable (fun x => ‖f x‖) ∧ ‖∑' x, f x‖ ≤ (∑' x, m x) * ‖p‖ ^ 4 := by
  intro m f
  have hle (x : Lattice) : ‖f x‖ ≤ m x * ‖p‖ ^ 4 := by
    have hb := phase_bound p x
    have hr := hb.trans (mul_le_mul_of_nonneg_right hp (latticeSize_nonneg x))
    have hpow := pow_le_pow_left₀ (norm_nonneg _) hb 4
    rw [mul_pow] at hpow
    simp only [f, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left (cosine_quartic _) (abs_nonneg _) |>.trans ?_
    refine mul_le_mul_of_nonneg_left
      (mul_le_mul hpow (Real.exp_le_exp.mpr hr) (Real.exp_pos _).le (by positivity))
      (abs_nonneg _) |>.trans_eq ?_
    dsimp [m]
    ring
  have hf := (hm.mul_right (‖p‖ ^ 4)).of_nonneg_of_le (fun _ => norm_nonneg _) hle
  refine ⟨hf, (norm_tsum_le_tsum_norm hf).trans ((hf.tsum_le_tsum hle
    (hm.mul_right (‖p‖ ^ 4))).trans_eq ?_)⟩
  exact tsum_mul_right

theorem fourthOrderExpansion {r : ℝ} {κ : Lattice → ℝ}
    (hκ : ∀ x, κ (quarterTurn x) = κ x) (hs : Summable (fun x => |κ x|))
    (hz : (∑' x, κ x) = 0) (h₂ : Summable (fun x => |κ x| * latticeSize x ^ 2))
    (h₄ : Summable (fun x => |κ x| * (latticeSize x ^ 4 * Real.exp (r * latticeSize x))))
    {p : Fin 2 → ℂ} (hp : ‖p‖ ≤ r) :
    ‖driftStripSymbol κ p - (driftAffine κ : ℂ) * momentumSquare p‖ ≤
      (∑' x, |κ x| * (latticeSize x ^ 4 * Real.exp (r * latticeSize x))) * ‖p‖ ^ 4 := by
  let f x := (κ x : ℂ) * (Complex.cos (phase p x) - (1 - phase p x ^ 2 / 2))
  let q x := -(κ x : ℂ) * phase p x ^ 2 / 2
  obtain ⟨hf, hbound⟩ := cosine_remainder_summable h₄ hp
  have hs' : Summable κ := Summable.of_norm (by simpa only [Real.norm_eq_abs] using hs)
  have hc : Summable (fun x => (κ x : ℂ)) := Complex.ofRealCLM.summable hs'
  have hc0 : (∑' x, (κ x : ℂ)) = 0 := by
    have h := Complex.ofRealCLM.map_tsum hs'
    rw [hz] at h
    exact h.symm
  have he (x : Lattice) : (κ x : ℂ) * Complex.cos (phase p x) = f x + (κ x : ℂ) + q x := by
    dsimp [f, q]
    ring
  unfold driftStripSymbol
  change ‖(∑' x, (κ x : ℂ) * Complex.cos (phase p x)) - _‖ ≤ _
  rw [tsum_congr he, (hf.of_norm.add hc).tsum_add (summed_quadratic_summable h₂ p),
    hf.of_norm.tsum_add hc, hc0]
  have hq : (∑' x, q x) = (driftAffine κ : ℂ) * momentumSquare p :=
    quadratic_eq_affine h₂ hκ p
  rw [hq, add_zero, add_sub_cancel_right]
  exact hbound

private theorem moment_unweighted {r : ℝ} (hr : 0 ≤ r) {κ : Lattice → ℝ} {n : ℕ}
    (hm : Summable (fun x => |κ x| * (latticeSize x ^ n * Real.exp (r * latticeSize x)))) :
    Summable (fun x => |κ x| * latticeSize x ^ n) ∧
      (∑' x, |κ x| * latticeSize x ^ n) ≤
        ∑' x, |κ x| * (latticeSize x ^ n * Real.exp (r * latticeSize x)) := by
  have hn (x : Lattice) : 0 ≤ |κ x| * latticeSize x ^ n :=
    mul_nonneg (abs_nonneg _) (pow_nonneg (latticeSize_nonneg x) _)
  have hle (x : Lattice) : |κ x| * latticeSize x ^ n ≤
      |κ x| * (latticeSize x ^ n * Real.exp (r * latticeSize x)) := by
    rw [← mul_assoc]
    exact le_mul_of_one_le_right (hn x)
      (Real.one_le_exp (mul_nonneg hr (latticeSize_nonneg x)))
  have hs := hm.of_nonneg_of_le hn hle
  exact ⟨hs, hs.tsum_le_tsum hle hm⟩

private theorem affine_le_moment {κ : Lattice → ℝ}
    (hm : Summable (fun x => |κ x| * latticeSize x ^ 2)) :
    |driftAffine κ| ≤ (∑' x, |κ x| * latticeSize x ^ 2) / 2 := by
  let m x := (x 0 : ℝ) ^ 2 * κ x
  have hle (x : Lattice) : |m x| ≤ |κ x| * latticeSize x ^ 2 := by
    have hcoord : |(x 0 : ℝ)| ≤ latticeSize x :=
      Finset.single_le_sum (fun i _ => abs_nonneg (x i : ℝ)) (Finset.mem_univ 0)
    rw [show |m x| = |κ x| * |(x 0 : ℝ)| ^ 2 by
      simp only [m, abs_mul, abs_pow, mul_comm]]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hcoord 2) (abs_nonneg _)
  have hs := hm.of_nonneg_of_le (fun _ => abs_nonneg _) hle
  have hn : |∑' x, m x| ≤ ∑' x, |m x| := by
    simpa only [Real.norm_eq_abs] using
      (norm_tsum_le_tsum_norm (f := m) (by simpa only [Real.norm_eq_abs] using hs))
  rw [driftAffine, abs_div, abs_neg, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
  exact div_le_div_of_nonneg_right (hn.trans (hs.tsum_le_tsum hle hm)) (by norm_num)

private theorem momentumSquare_bound (p : Fin 2 → ℂ) :
    ‖momentumSquare p‖ ≤ 2 * ‖p‖ ^ 2 := by
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin 2, ‖p‖ ^ 2 := Finset.sum_le_sum fun i _ => by
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm p i) 2
    _ = _ := by simp

theorem stripVanishingBounds {h : ℝ} (hh : 0 < h) :
    ∃ C : ℝ, 0 < C ∧ ∀ {κ : Lattice → ℝ} {B : ℝ}, 0 ≤ B →
    Summable (fun x => |κ x| * Real.exp (h * latticeSize x)) →
    (∀ x, κ (quarterTurn x) = κ x) → (∑' x, κ x) = 0 →
    driftStripNorm κ h ≤ ENNReal.ofReal B →
    ∀ p ∈ Bg.momentumStrip h,
      ‖driftStripSymbol κ p‖ ≤ C * B * ‖p‖ ^ 2 ∧
        (driftAffine κ = 0 → ‖driftStripSymbol κ p‖ ≤ C * B * ‖p‖ ^ 4) := by
  obtain ⟨M₂, hM₂, hm₂⟩ := stripMomentBound hh 2
  obtain ⟨M₄, hM₄, hm₄⟩ := stripMomentBound hh 4
  let r := h / 4
  have hr : 0 < r := by dsimp [r]; positivity
  let C₂ := M₂ + M₄ * r ^ 2 + (r ^ 2)⁻¹
  let C₄ := M₄ + (r ^ 4)⁻¹
  have hC₂ : 0 < C₂ := by dsimp [C₂]; positivity
  have hC₄ : 0 < C₄ := by dsimp [C₄]; positivity
  refine ⟨max C₂ C₄, hC₂.trans_le (le_max_left _ _), ?_⟩
  intro κ B hB hs ht hz hstrip p hp
  have he := even_of_turn ht
  obtain ⟨hw, _⟩ := stripKernel_of_bound hh hB hs he hstrip
  obtain ⟨_, _, hwc, _⟩ := stripKernel hh hs he
  have hglob := hw.2.2 p hp
  rw [hwc p hp] at hglob
  have hmain : ‖driftStripSymbol κ p‖ ≤ C₂ * B * ‖p‖ ^ 2 ∧
      (driftAffine κ = 0 → ‖driftStripSymbol κ p‖ ≤ C₄ * B * ‖p‖ ^ 4) := by
    by_cases hsml : ‖p‖ ≤ r
    · obtain ⟨h₂, hsum₂⟩ := hm₂ hB hs he hstrip
      obtain ⟨h₄, hsum₄⟩ := hm₄ hB hs he hstrip
      obtain ⟨h₂', hsum₂'⟩ := moment_unweighted hr.le h₂
      have hq := fourthOrderExpansion ht (summable_kernel hh.le hs) hz h₂' h₄ hsml
      have hq' := hq.trans (mul_le_mul_of_nonneg_right hsum₄ (by positivity))
      have hAffine := (affine_le_moment h₂').trans
        (div_le_div_of_nonneg_right (hsum₂'.trans hsum₂) (by norm_num))
      have hf : ‖(driftAffine κ : ℂ) * momentumSquare p‖ ≤ M₂ * B * ‖p‖ ^ 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        refine (mul_le_mul hAffine (momentumSquare_bound p)
          (norm_nonneg _) (by positivity)).trans_eq ?_
        ring
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hsml 2
      constructor
      · have hb : M₄ * B * ‖p‖ ^ 4 ≤ M₄ * B * r ^ 2 * ‖p‖ ^ 2 := by
          conv_lhs => rw [show ‖p‖ ^ 4 = ‖p‖ ^ 2 * ‖p‖ ^ 2 by ring, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by positivity))
            (sq_nonneg _)
        calc
          _ ≤ ‖driftStripSymbol κ p - (driftAffine κ : ℂ) * momentumSquare p‖ +
              ‖(driftAffine κ : ℂ) * momentumSquare p‖ := by
            simpa only [sub_add_cancel] using norm_add_le
              (driftStripSymbol κ p - (driftAffine κ : ℂ) * momentumSquare p)
              ((driftAffine κ : ℂ) * momentumSquare p)
          _ ≤ (M₂ + M₄ * r ^ 2) * B * ‖p‖ ^ 2 := (add_le_add (hq'.trans hb) hf).trans_eq (by ring)
          _ ≤ _ := by
            gcongr
            exact le_add_of_nonneg_right (by positivity : 0 ≤ (r ^ 2)⁻¹)
      · intro hzero
        rw [hzero, Complex.ofReal_zero, zero_mul, sub_zero] at hq'
        refine hq'.trans ?_
        gcongr
        exact le_add_of_nonneg_right (by positivity : 0 ≤ (r ^ 4)⁻¹)
    · have hrp : r ≤ ‖p‖ := le_of_not_ge hsml
      have hlarge (n : ℕ) : B ≤ ((r ^ n)⁻¹ * B) * ‖p‖ ^ n := by
        have heq : B = ((r ^ n)⁻¹ * B) * r ^ n := by field_simp
        exact heq.le.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hrp n)
          (by positivity))
      refine ⟨hglob.trans ((hlarge 2).trans ?_), fun _ => hglob.trans ((hlarge 4).trans ?_)⟩
      · gcongr
        exact le_add_of_nonneg_left (by positivity : 0 ≤ M₂ + M₄ * r ^ 2)
      · gcongr
        exact le_add_of_nonneg_left hM₄.le
  exact ⟨hmain.1.trans (by gcongr; exact le_max_left _ _),
    fun hz => (hmain.2 hz).trans (by gcongr; exact le_max_right _ _)⟩

private theorem cos_sub_one_norm (z : ℂ) :
    ‖Complex.cos z - 1‖ ≤ ‖z‖ ^ 2 * Real.exp ‖z‖ := by
  let w := z * Complex.I
  have hw : ‖w‖ = ‖z‖ := by simp [w]
  have h (v : ℂ) : ‖Complex.exp v - (1 + v)‖ ≤ ‖v‖ ^ 2 * Real.exp ‖v‖ := by
    simpa [Finset.sum_range_succ] using Complex.norm_exp_sub_sum_le_norm_mul_exp v 2
  have he : Complex.cos z - 1 =
      ((Complex.exp w - (1 + w)) + (Complex.exp (-w) - (1 + -w))) / 2 := by
    rw [Complex.cos, neg_mul]
    dsimp [w]
    ring
  rw [he, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
  have hs := (norm_add_le _ _).trans (add_le_add (h w) (h (-w)))
  rw [norm_neg, hw] at hs
  linarith

private theorem sin_norm_le (z : ℂ) :
    ‖Complex.sin z‖ ≤ ‖z‖ * Real.exp ‖z‖ := by
  let w := z * Complex.I
  have hw : ‖w‖ = ‖z‖ := by simp [w]
  have h (v : ℂ) : ‖Complex.exp v - 1‖ ≤ ‖v‖ * Real.exp ‖v‖ := by
    simpa using Complex.norm_exp_sub_sum_le_norm_mul_exp v 1
  have he : Complex.sin z =
      ((Complex.exp (-w) - 1) - (Complex.exp w - 1)) * Complex.I / 2 := by
    rw [Complex.sin, neg_mul]
    dsimp [w]
    ring
  rw [he, norm_div, norm_mul, Complex.norm_I, mul_one, show ‖(2 : ℂ)‖ = 2 by norm_num]
  have hs := (norm_sub_le _ _).trans (add_le_add (h (-w)) (h w))
  rw [norm_neg, hw] at hs
  linarith

private theorem cosine_shift (a : ℝ) (z : ℂ) :
    ‖Complex.cos ((a : ℂ) + z) - Complex.cos (a : ℂ)‖ ≤
      (‖z‖ ^ 2 + |a| * ‖z‖) * Real.exp ‖z‖ := by
  rw [Complex.cos_add]
  rw [show Complex.cos (a : ℂ) * Complex.cos z - Complex.sin (a : ℂ) * Complex.sin z -
    Complex.cos (a : ℂ) = Complex.cos (a : ℂ) * (Complex.cos z - 1) -
      Complex.sin (a : ℂ) * Complex.sin z by ring]
  refine (norm_sub_le _ _).trans ?_
  simp only [norm_mul, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.norm_real,
    Real.norm_eq_abs]
  have hc := mul_le_mul (Real.abs_cos_le_one a) (cos_sub_one_norm z)
    (norm_nonneg _) zero_le_one
  have hs := mul_le_mul Real.abs_sin_le_abs (sin_norm_le z) (norm_nonneg _) (abs_nonneg a)
  exact (add_le_add hc hs).trans_eq (by ring)

theorem stripSymbolTilt {r : ℝ} {κ : Lattice → ℝ}
    (hm : Summable (fun x => |κ x| * (latticeSize x ^ 2 * Real.exp (r * latticeSize x))))
    (hs : Summable (fun x => |κ x|)) (q : Fin 2 → ℝ) {v : Fin 2 → ℂ} (hv : ‖v‖ ≤ r) :
    ‖driftStripSymbol κ (realMomentum q + v) - (formSymbol κ q : ℂ)‖ ≤
      (∑' x, |κ x| * (latticeSize x ^ 2 * Real.exp (r * latticeSize x))) *
        (‖v‖ ^ 2 + ‖q‖ * ‖v‖) := by
  let a (x : Lattice) : ℝ := ∑ i, q i * (x i : ℝ)
  let f x := (κ x : ℂ) * (Complex.cos ((a x : ℂ) + phase v x) - Complex.cos (a x : ℂ))
  let W := ‖v‖ ^ 2 + ‖q‖ * ‖v‖
  have hle (x : Lattice) : ‖f x‖ ≤
      W * (|κ x| * (latticeSize x ^ 2 * Real.exp (r * latticeSize x))) := by
    have ha : |a x| ≤ ‖q‖ * latticeSize x := norm_phase_le q x
    have hb := phase_bound v x
    have ht := hb.trans (mul_le_mul_of_nonneg_right hv (latticeSize_nonneg x))
    simp only [f, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc
      _ ≤ |κ x| * ((‖phase v x‖ ^ 2 + |a x| * ‖phase v x‖) * Real.exp ‖phase v x‖) :=
        mul_le_mul_of_nonneg_left (cosine_shift _ _) (abs_nonneg _)
      _ ≤ |κ x| * (((‖v‖ * latticeSize x) ^ 2 +
          (‖q‖ * latticeSize x) * (‖v‖ * latticeSize x)) * Real.exp (r * latticeSize x)) := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        apply mul_le_mul _ (Real.exp_le_exp.mpr ht) (Real.exp_pos _).le
        · exact add_nonneg (sq_nonneg _) (mul_nonneg
            (mul_nonneg (norm_nonneg _) (latticeSize_nonneg x))
            (mul_nonneg (norm_nonneg _) (latticeSize_nonneg x)))
        · exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) hb 2)
            (mul_le_mul ha hb (norm_nonneg _) (mul_nonneg (norm_nonneg _) (latticeSize_nonneg x)))
      _ = _ := by dsimp [W]; ring
  have hf := (hm.mul_left W).of_nonneg_of_le (fun _ => norm_nonneg _) hle
  have hreal := summable_real_wave hs q
  have hrc : Summable (fun x => (κ x : ℂ) * Complex.cos (a x : ℂ)) := by
    simpa only [a, Complex.ofRealCLM_apply, Complex.ofReal_mul, Complex.ofReal_cos] using
      Complex.ofRealCLM.summable hreal
  have hrcSum : (∑' x, (κ x : ℂ) * Complex.cos (a x : ℂ)) = (formSymbol κ q : ℂ) := by
    simp only [formSymbol]
    simpa only [a, Complex.ofRealCLM_apply, Complex.ofReal_mul, Complex.ofReal_cos] using
      (Complex.ofRealCLM.map_tsum hreal).symm
  have hphase (x : Lattice) : phase (realMomentum q + v) x = (a x : ℂ) + phase v x := by
    simp only [phase, Pi.add_apply, add_mul, Finset.sum_add_distrib, realMomentum, a,
      Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_intCast]
  have he (x : Lattice) :
      (κ x : ℂ) * Complex.cos (phase (realMomentum q + v) x) =
        f x + (κ x : ℂ) * Complex.cos (a x : ℂ) := by
    rw [hphase]
    dsimp [f]
    ring
  unfold driftStripSymbol
  change ‖(∑' x, (κ x : ℂ) * Complex.cos (phase (realMomentum q + v) x)) - _‖ ≤ _
  rw [tsum_congr he, hf.of_norm.tsum_add hrc, hrcSum, add_sub_cancel_right]
  exact (norm_tsum_le_tsum_norm hf).trans ((hf.tsum_le_tsum hle (hm.mul_left W)).trans_eq
    (by rw [tsum_mul_left, mul_comm]))

theorem stripNorm_finite {h : ℝ} {κ : Lattice → ℝ} (hh : 0 < h)
    (hs : Summable (fun x => |κ x| * Real.exp (h * latticeSize x)))
    (he : ∀ x, κ (-x) = κ x) : driftStripNorm κ h ≠ ∞ := by
  obtain ⟨B, hB, heq, _⟩ := stripKernel hh hs he
  have hb : driftStripNorm κ h ≤ ENNReal.ofReal B := by
    unfold driftStripNorm
    refine iSup₂_le fun p hp => ENNReal.ofReal_le_ofReal ?_
    rw [← heq p hp]
    exact hB.2.2 p hp
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hb

private theorem wave_summable {h : ℝ} {κ : Lattice → ℝ} (hh : 0 < h)
    (hs : Summable (fun x => |κ x| * Real.exp (h * latticeSize x)))
    {p : Fin 2 → ℂ} (hp : p ∈ Bg.momentumStrip h) :
    Summable (fun x => ‖(κ x : ℂ) * Bg.latticeWave p x‖) := by
  have hs' : Summable (fun x => Real.exp (h * latticeSize x) * ‖(κ x : ℂ)‖) := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, mul_comm] using hs
  exact (Bg.KernelSymbol.proof h _ hh (fun x => (κ x : ℂ)) hs' le_rfl).2.1 p hp

theorem stripSymbol_sub {h : ℝ} {κ κ' : Lattice → ℝ} (hh : 0 < h)
    (hs : Summable (fun x => |κ x| * Real.exp (h * latticeSize x)))
    (hs' : Summable (fun x => |κ' x| * Real.exp (h * latticeSize x)))
    (he : ∀ x, κ (-x) = κ x) (he' : ∀ x, κ' (-x) = κ' x)
    {p : Fin 2 → ℂ} (hp : p ∈ Bg.momentumStrip h) :
    driftStripSymbol (κ - κ') p = driftStripSymbol κ p - driftStripSymbol κ' p := by
  have hw := wave_summable hh hs hp
  have hw' := wave_summable hh hs' hp
  have hwδ := wave_summable hh (weighted_sub hs hs') hp
  have heδ : ∀ x, (κ - κ') (-x) = (κ - κ') x := by intro x; simp only [Pi.sub_apply, he, he']
  unfold driftStripSymbol
  rw [← waveSymbol_eq_cos heδ _ hwδ, ← waveSymbol_eq_cos he _ hw, ← waveSymbol_eq_cos he' _ hw']
  simp only [waveSymbol, Pi.sub_apply, Complex.ofReal_sub, sub_mul]
  exact hw.of_norm.tsum_sub hw'.of_norm

theorem affine_sub {κ κ' : Lattice → ℝ}
    (hκ : Summable (fun x => |κ x| * latticeSize x ^ 2))
    (hκ' : Summable (fun x => |κ' x| * latticeSize x ^ 2)) :
    driftAffine (κ - κ') = driftAffine κ - driftAffine κ' := by
  have h := moment_coord_sq hκ 0 0
  have h' := moment_coord_sq hκ' 0 0
  simp only [driftAffine, Pi.sub_apply, pow_two, mul_sub]
  rw [h.tsum_sub h']
  ring

end SigmaModel.DriftSchur
